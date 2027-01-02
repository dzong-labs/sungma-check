use std::sync::Arc;

use axum::{
    Extension, Router,
    extract::{Request as HttpRequest, State},
    http::{
        HeaderMap, HeaderValue,
        header::{AUTHORIZATION, CACHE_CONTROL},
    },
    middleware::{Next, from_fn_with_state, map_response},
    response::Response,
    routing::post,
};
use sungma_check::{HeadReader, NameReader, NamedSubject, Question, ReaderFactory};
use time::OffsetDateTime;

use super::{
    Limiter, TraceIds,
    body::{self, Asked},
    reply::{Outcome, over_limit},
    trace,
};
use crate::{
    Caller, Clock, Request, RequestId, RequestRecord, Service,
    eventing::{EventStore, TraceId, UniqueIds},
    log,
    tokens::{Cause, Claims, KeyFetcher, TokenError, Validator},
};

pub struct Sources<C, I, T> {
    pub clock: C,
    pub ids: I,
    pub trace_ids: T,
}

#[derive(Clone)]
struct Known {
    received_at: OffsetDateTime,
    claims: Claims,
    token: String,
}

struct Gate<K, C, I, T> {
    validator: Arc<Validator<K, C>>,
    sources: Sources<C, I, T>,
}

struct Desk<S, K, C, I, T> {
    service: Arc<S>,
    gate: Arc<Gate<K, C, I, T>>,
}

type Served<H, N, F, E, R, J, K, C, I, T> = State<Arc<Desk<Service<H, N, F, E, R, J>, K, C, I, T>>>;

pub fn router<H, N, F, E, R, J, K, C, I, T>(
    service: Arc<Service<H, N, F, E, R, J>>,
    validator: Arc<Validator<K, C>>,
    limiter: Arc<Limiter<C>>,
    sources: Sources<C, I, T>,
) -> Router
where
    H: HeadReader + Send + Sync + 'static,
    N: NameReader + Send + Sync + 'static,
    F: ReaderFactory + Send + Sync + 'static,
    E: EventStore<RequestRecord> + Send + Sync + 'static,
    R: Clock + Send + Sync + 'static,
    J: UniqueIds + Send + Sync + 'static,
    K: KeyFetcher + Send + Sync + 'static,
    C: Clock + Send + Sync + 'static,
    I: UniqueIds + Send + Sync + 'static,
    T: TraceIds + Send + Sync + 'static,
{
    let gate = Arc::new(Gate { validator, sources });
    let desk = Arc::new(Desk {
        service,
        gate: Arc::clone(&gate),
    });
    let check = post(check::<H, N, F, E, R, J, K, C, I, T>)
        .with_state(desk)
        .route_layer(from_fn_with_state(limiter, limit::<C>))
        .route_layer(from_fn_with_state(gate, authenticate::<K, C, I, T>));
    Router::new()
        .route("/check", check)
        .layer(map_response(no_store))
}

pub(super) async fn no_store(mut response: Response) -> Response {
    let no_store = HeaderValue::from_static("no-store");
    response.headers_mut().insert(CACHE_CONTROL, no_store);
    response
}

fn bearer(headers: &HeaderMap) -> Result<String, TokenError> {
    let mut values = headers.get_all(AUTHORIZATION).iter();
    let first = values.next();
    if values.next().is_some() {
        return Err(Cause::Malformed.into());
    }
    let parts = first
        .and_then(|value| value.to_str().ok())
        .and_then(|value| value.split_once(' '));
    parts
        .filter(|(scheme, _)| scheme.eq_ignore_ascii_case("bearer"))
        .map(|(_, token)| token.trim_start_matches(' ').to_owned())
        .ok_or_else(|| Cause::Missing.into())
}

async fn authenticate<K, C, I, T>(
    State(gate): State<Arc<Gate<K, C, I, T>>>,
    mut request: HttpRequest,
    next: Next,
) -> Response
where
    K: KeyFetcher + Send + Sync + 'static,
    C: Clock + Send + Sync + 'static,
    I: UniqueIds + Send + Sync + 'static,
    T: Send + Sync + 'static,
{
    let received_at = gate.sources.clock.now();
    let checked = match bearer(request.headers()) {
        Ok(token) => gate
            .validator
            .validate(&token)
            .await
            .map(|claims| (claims, token)),
        Err(error) => Err(error),
    };
    match checked {
        Ok((claims, token)) => {
            request.extensions_mut().insert(Known {
                received_at,
                claims,
                token,
            });
            next.run(request).await
        }
        Err(error) => Outcome::Bearer(error).respond(gate.sources.ids.next()),
    }
}

async fn limit<C>(
    State(limiter): State<Arc<Limiter<C>>>,
    Extension(known): Extension<Known>,
    request: HttpRequest,
    next: Next,
) -> Response
where
    C: Clock + Send + Sync + 'static,
{
    if limiter.take(&known.claims.client_id) {
        next.run(request).await
    } else {
        over_limit()
    }
}

async fn check<H, N, F, E, R, J, K, C, I, T>(
    State(desk): Served<H, N, F, E, R, J, K, C, I, T>,
    Extension(known): Extension<Known>,
    request: HttpRequest,
) -> Response
where
    H: HeadReader + Send + Sync + 'static,
    N: NameReader + Send + Sync + 'static,
    F: ReaderFactory + Send + Sync + 'static,
    E: EventStore<RequestRecord> + Send + Sync + 'static,
    R: Clock + Send + Sync + 'static,
    J: UniqueIds + Send + Sync + 'static,
    K: KeyFetcher + Send + Sync + 'static,
    C: Clock + Send + Sync + 'static,
    I: UniqueIds + Send + Sync + 'static,
    T: TraceIds + Send + Sync + 'static,
{
    let sources = &desk.gate.sources;
    let request_id = sources.ids.next();
    let (head, body) = request.into_parts();
    let outcome = match body::read(&head, body).await {
        Ok(asked) => {
            let trace_id = trace::given(&head.headers).unwrap_or_else(|| sources.trace_ids.next());
            let id = RequestId(request_id.clone());
            let validator = Arc::clone(&desk.gate.validator);
            let service = Arc::clone(&desk.service);
            let answering = answer(service, validator, known, asked, id.clone(), trace_id);
            tokio::spawn(async move {
                tokio::spawn(answering).await.unwrap_or_else(|_| {
                    log::panicked(&id, trace_id);
                    Outcome::Panicked
                })
            })
            .await
            .unwrap_or(Outcome::Panicked)
        }
        Err(outcome) => outcome,
    };
    outcome.respond(request_id)
}

async fn answer<H, N, F, E, R, J, K, C>(
    service: Arc<Service<H, N, F, E, R, J>>,
    validator: Arc<Validator<K, C>>,
    known: Known,
    asked: Asked,
    id: RequestId,
    trace_id: TraceId,
) -> Outcome
where
    H: HeadReader + Sync,
    N: NameReader + Sync,
    F: ReaderFactory + Sync,
    E: EventStore<RequestRecord> + Sync,
    R: Clock + Sync,
    J: UniqueIds + Sync,
    K: KeyFetcher + Send + Sync + 'static,
    C: Clock + Send + Sync + 'static,
{
    let subject = if asked.subject_token == known.token {
        known.claims.identity.clone()
    } else {
        match validator.validate(&asked.subject_token).await {
            Ok(claims) => claims.identity,
            Err(error) => {
                if let TokenError::CannotTell(cause) = &error {
                    log::failed(&id, trace_id, "subject_token", cause);
                }
                return Outcome::Subject(error);
            }
        }
    };
    let request = Request {
        id,
        received_at: known.received_at,
        trace_id,
        caller: Caller {
            identity: known.claims.identity,
            client_id: known.claims.client_id,
        },
        question: Question {
            set: asked.set,
            subject: NamedSubject::Identity(subject),
            floor: asked.floor,
        },
    };
    Outcome::Answered(service.answer(request).await)
}
