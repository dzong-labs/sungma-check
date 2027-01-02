use std::{sync::Arc, time::Duration};

use axum::{
    Extension, Router,
    extract::{Request as HttpRequest, State},
    http::{
        HeaderMap, HeaderName, HeaderValue,
        header::{AUTHORIZATION, CACHE_CONTROL},
    },
    middleware::{Next, from_fn_with_state, map_response},
    response::Response,
    routing::post,
};
use sungma_check::{HeadReader, NameReader, NamedSubject, Question, ReaderFactory};
use time::OffsetDateTime;

use super::{
    Limiter, address,
    body::{self, Asked},
    reply::{Outcome, over_limit},
    trace,
};
use crate::{
    Caller, Clock, KnownRequest, Refusals, RefusedCounts, RefusedRequest, Request, RequestId,
    RequestRecord, Service, UnauthenticatedRequest, UnknownRequest,
    eventing::{EventStore, TraceId, TraceIds, UniqueIds},
    log,
    refusals::TurnedAway,
    server::InFlight,
    tokens::{Cause, KeyFetcher, TokenError, Validator},
};

pub struct Sources<C, I, T> {
    pub clock: C,
    pub ids: I,
    pub trace_ids: T,
}

#[derive(Clone)]
struct Known {
    received_at: OffsetDateTime,
    caller: Caller,
    token: String,
}

struct Gate<K, C, I, T, X> {
    validator: Arc<Validator<K, C>>,
    limiter: Arc<Limiter<C>>,
    refusals: Arc<X>,
    address_header: Option<HeaderName>,
    request_wait: Duration,
    sources: Sources<C, I, T>,
}

struct Desk<S, G> {
    service: Arc<S>,
    gate: Arc<G>,
}

type Gated<K, C, I, T, X> = State<Arc<Gate<K, C, I, T, X>>>;

type Served<H, N, F, E, R, J, K, C, I, T, X> =
    State<Arc<Desk<Service<H, N, F, E, R, J>, Gate<K, C, I, T, X>>>>;

pub fn router<H, N, F, E, R, J, K, C, I, T, Q, D, W, U>(
    service: Arc<Service<H, N, F, E, R, J>>,
    validator: Arc<Validator<K, C>>,
    limiter: Arc<Limiter<C>>,
    refusals: Arc<Refusals<Q, D, W, U>>,
    address_header: Option<HeaderName>,
    request_wait: Duration,
    sources: Sources<C, I, T>,
) -> Router
where
    H: HeadReader + Send + Sync + 'static,
    N: NameReader + Send + Sync + 'static,
    F: ReaderFactory + Send + Sync + 'static,
    E: EventStore<RequestRecord> + EventStore<RefusedRequest> + Send + Sync + 'static,
    R: Clock + Send + Sync + 'static,
    J: UniqueIds + Send + Sync + 'static,
    K: KeyFetcher + Send + Sync + 'static,
    C: Clock + Send + Sync + 'static,
    I: UniqueIds + Send + Sync + 'static,
    T: TraceIds + Send + Sync + 'static,
    Q: EventStore<UnauthenticatedRequest> + EventStore<RefusedCounts> + Send + Sync + 'static,
    D: Clock + Send + Sync + 'static,
    W: UniqueIds + Send + Sync + 'static,
    U: TraceIds + Send + Sync + 'static,
{
    let gate = Arc::new(Gate {
        validator,
        limiter,
        refusals,
        address_header,
        request_wait,
        sources,
    });
    let desk = Arc::new(Desk {
        service,
        gate: Arc::clone(&gate),
    });
    let check = post(check::<H, N, F, E, R, J, K, C, I, T, Refusals<Q, D, W, U>>)
        .with_state(desk)
        .route_layer(from_fn_with_state(
            Arc::clone(&gate),
            limit::<K, C, I, T, Refusals<Q, D, W, U>>,
        ))
        .route_layer(from_fn_with_state(
            gate,
            authenticate::<K, C, I, T, Refusals<Q, D, W, U>>,
        ));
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

async fn authenticate<K, C, I, T, X>(
    State(gate): Gated<K, C, I, T, X>,
    request: HttpRequest,
    next: Next,
) -> Response
where
    K: KeyFetcher + Send + Sync + 'static,
    C: Clock + Send + Sync + 'static,
    I: UniqueIds + Send + Sync + 'static,
    T: TraceIds + Send + Sync + 'static,
    X: TurnedAway + Send + Sync + 'static,
{
    let received_at = gate.sources.clock.now();
    let trace_id = trace::given(request.headers());
    let held = request.extensions().get::<InFlight>().cloned();
    let serving = admit(Arc::clone(&gate), received_at, request, next);
    let tracked = async move {
        let _held = held;
        serving.await
    };
    tokio::spawn(tracked).await.unwrap_or_else(|_| {
        let request_id = gate.sources.ids.next();
        let trace_id = trace_id.unwrap_or_else(|| gate.sources.trace_ids.next());
        log::panicked(&RequestId(request_id.clone()), trace_id);
        Outcome::Panicked.respond(request_id)
    })
}

async fn admit<K, C, I, T, X>(
    gate: Arc<Gate<K, C, I, T, X>>,
    received_at: OffsetDateTime,
    mut request: HttpRequest,
    next: Next,
) -> Response
where
    K: KeyFetcher + Send + Sync + 'static,
    C: Clock + Send + Sync + 'static,
    I: UniqueIds + Send + Sync + 'static,
    T: TraceIds + Send + Sync + 'static,
    X: TurnedAway + Send + Sync + 'static,
{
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
                caller: Caller {
                    identity: claims.identity,
                    client_id: claims.client_id,
                },
                token,
            });
            next.run(request).await
        }
        Err(error) => {
            let request_id = gate.sources.ids.next();
            let trace_id =
                trace::given(request.headers()).unwrap_or_else(|| gate.sources.trace_ids.next());
            let (cause, identity) = error.cause_and_identity();
            let record = UnauthenticatedRequest {
                request: UnknownRequest {
                    id: RequestId(request_id.clone()),
                    received_at,
                    address: address::seen(&request, gate.address_header.as_ref()),
                },
                cause,
                identity: identity.cloned(),
            };
            gate.refusals.unauthenticated(trace_id, record).await;
            Outcome::Bearer(error).respond(request_id)
        }
    }
}

async fn limit<K, C, I, T, X>(
    State(gate): Gated<K, C, I, T, X>,
    Extension(known): Extension<Known>,
    request: HttpRequest,
    next: Next,
) -> Response
where
    K: Send + Sync + 'static,
    C: Clock + Send + Sync + 'static,
    I: Send + Sync + 'static,
    T: Send + Sync + 'static,
    X: TurnedAway + Send + Sync + 'static,
{
    if gate.limiter.take(&known.caller.client_id) {
        next.run(request).await
    } else {
        gate.refusals.over_limit(&known.caller.client_id);
        over_limit()
    }
}

async fn check<H, N, F, E, R, J, K, C, I, T, X>(
    State(desk): Served<H, N, F, E, R, J, K, C, I, T, X>,
    Extension(known): Extension<Known>,
    request: HttpRequest,
) -> Response
where
    H: HeadReader + Send + Sync + 'static,
    N: NameReader + Send + Sync + 'static,
    F: ReaderFactory + Send + Sync + 'static,
    E: EventStore<RequestRecord> + EventStore<RefusedRequest> + Send + Sync + 'static,
    R: Clock + Send + Sync + 'static,
    J: UniqueIds + Send + Sync + 'static,
    K: KeyFetcher + Send + Sync + 'static,
    C: Clock + Send + Sync + 'static,
    I: UniqueIds + Send + Sync + 'static,
    T: TraceIds + Send + Sync + 'static,
    X: Send + Sync + 'static,
{
    let sources = &desk.gate.sources;
    let request_id = sources.ids.next();
    let (head, body) = request.into_parts();
    let trace_id = trace::given(&head.headers).unwrap_or_else(|| sources.trace_ids.next());
    let id = RequestId(request_id.clone());
    let received_at = known.received_at;
    let caller = known.caller.clone();
    let outcome = match body::read(&head, body, desk.gate.request_wait).await {
        Ok(asked) => {
            let validator = Arc::clone(&desk.gate.validator);
            let service = Arc::clone(&desk.service);
            let answering = answer(service, validator, known, asked, id.clone(), trace_id);
            tokio::spawn(answering).await.unwrap_or_else(|_| {
                log::panicked(&id, trace_id);
                Outcome::Panicked
            })
        }
        Err(outcome) => outcome,
    };
    if let Some(cause) = outcome.refusal() {
        let request = KnownRequest {
            id,
            received_at,
            caller,
        };
        let refused = RefusedRequest { request, cause };
        desk.service.refused(trace_id, refused).await;
    }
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
        known.caller.identity.clone()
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
        caller: known.caller,
        question: Question {
            set: asked.set,
            subject: NamedSubject::Identity(subject),
            floor: asked.floor,
        },
    };
    Outcome::Answered(service.answer(request).await)
}
