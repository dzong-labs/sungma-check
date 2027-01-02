mod common;
mod issuer;

use std::{
    collections::HashMap,
    convert::Infallible,
    num::NonZeroU32,
    sync::{
        Arc,
        atomic::{AtomicU64, AtomicUsize, Ordering},
    },
    time::Duration,
};

use axum::{
    Router,
    body::{Body, Bytes, to_bytes},
    http::{HeaderMap, HeaderValue, Request, StatusCode, header},
};
use common::{FakeEvents, Fixed, Mode, NEW_TRACE, Panics, World, checkers, files, recorder, set};
use futures_util::stream;
use issuer::{AUDIENCE, FakeKeys, ISSUER, ManualClock, NOW, Signer, TestResult, claims, with};
use proptest::{
    prelude::*,
    test_runner::{Config, TestRunner},
};
use serde_json::{Value, json};
use sungma_check::{
    NamedSubject,
    testkit::{down, garbled},
};
use sungma_check_service::{
    ClientId, Clock, RequestRecord,
    eventing::{Event, EventStore, TraceId, UniqueIds, Unrecorded},
    http::{Limiter, RandomTraceIds, Sources, TraceIds, router},
    settings::RateLimit,
    tokens::{Settings, Validator},
};
use tokio::{
    io::{AsyncReadExt, AsyncWriteExt},
    net::{TcpListener, TcpStream},
    runtime::Builder,
    sync::watch,
};
use tower::ServiceExt;

const LARGEST: usize = 16_384;
const FORBIDDEN: &str =
    "the caller isn't a checker of the relation, or no relation of the name is live";
const UNAVAILABLE: &str = "the service can't answer now; try again";
const FAILED: &str = "the service failed, and another try won't clear it";
const FLOOR_AHEAD: &str = "the revision is ahead of the latest; try again";

#[derive(Default)]
struct Ids(AtomicU64);

impl UniqueIds for Ids {
    fn next(&self) -> String {
        format!("sungma-{}", self.0.fetch_add(1, Ordering::Relaxed) + 1)
    }
}

struct Rig<E = FakeEvents> {
    router: Router,
    world: World,
    events: E,
    keys: FakeKeys,
    clock: ManualClock,
    signer: Signer,
}

struct Got {
    status: StatusCode,
    headers: HeaderMap,
    body: Value,
    text: String,
}

impl Got {
    fn error(&self) -> &str {
        self.body.get("error").and_then(Value::as_str).unwrap_or("")
    }

    fn code(&self) -> &str {
        self.body.get("code").and_then(Value::as_str).unwrap_or("")
    }

    fn header(&self, name: header::HeaderName) -> Option<&str> {
        self.headers.get(name).and_then(|value| value.to_str().ok())
    }
}

fn limit(requests: u32, clients: &[(&str, u32)]) -> TestResult<RateLimit> {
    let rate = |requests| NonZeroU32::new(requests).ok_or("a rate of zero");
    let mut own = HashMap::new();
    for (client, requests) in clients {
        own.insert(ClientId((*client).into()), rate(*requests)?);
    }
    Ok(RateLimit {
        requests_per_second: rate(requests)?,
        clients: own,
    })
}

fn rig_of<E>(world: World, events: E, rate_limit: RateLimit) -> TestResult<Rig<E>>
where
    E: EventStore<RequestRecord> + Clone + Send + Sync + 'static,
{
    let signer = Signer::new("k1")?;
    let keys = FakeKeys::new(&[&signer]);
    let clock = ManualClock::default();
    let settings = Settings::new(ISSUER.into(), AUDIENCE.into());
    let validator = Validator::new(settings, keys.clone(), clock.clone());
    let service = world.serve_with(Arc::new(recorder(events.clone())));
    let sources = Sources {
        clock: clock.clone(),
        ids: Ids::default(),
        trace_ids: Fixed,
    };
    let limiter = Limiter::new(rate_limit, clock.clone());
    let router = router(
        Arc::new(service),
        Arc::new(validator),
        Arc::new(limiter),
        sources,
    );
    Ok(Rig {
        router,
        world,
        events,
        keys,
        clock,
        signer,
    })
}

fn rig_over(world: World) -> TestResult<Rig> {
    rig_of(world, FakeEvents::default(), limit(1000, &[])?)
}

fn rig() -> TestResult<Rig> {
    rig_over(files()?)
}

fn body_of(set: &str, subject_token: &str) -> Value {
    json!({ "set": set, "subject_token": subject_token })
}

fn post(authorization: Option<&str>, body: impl Into<Body>) -> TestResult<Request<Body>> {
    let mut request = Request::post("/check").header(header::CONTENT_TYPE, "application/json");
    if let Some(token) = authorization {
        request = request.header(header::AUTHORIZATION, format!("Bearer {token}"));
    }
    Ok(request.body(body.into())?)
}

fn size(request: &Request<Body>, body: usize) -> usize {
    let line = format!("{} {} HTTP/1.1\r\n", request.method(), request.uri());
    let headers: usize = request
        .headers()
        .iter()
        .map(|(name, value)| name.as_str().len() + 2 + value.len() + 2)
        .sum();
    line.len() + headers + 2 + body
}

impl<E> Rig<E> {
    fn token(&self, sub: &str) -> TestResult<String> {
        let client = format!("{sub}-client");
        self.signer
            .sign(&with(claims(), json!({ "sub": sub, "client_id": client }))?)
    }

    async fn send(&self, request: Request<Body>) -> TestResult<Got> {
        let response = self.router.clone().oneshot(request).await?;
        let (parts, body) = response.into_parts();
        let bytes = to_bytes(body, usize::MAX).await?;
        let text = String::from_utf8(bytes.to_vec())?;
        Ok(Got {
            status: parts.status,
            headers: parts.headers,
            body: serde_json::from_str(&text).unwrap_or(Value::Null),
            text,
        })
    }

    async fn send_as(&self, caller: &str, body: impl Into<Body>) -> TestResult<Got> {
        self.send(post(Some(&self.token(caller)?), body)?).await
    }

    async fn ask(&self, caller: &str, set: &str, subject: &str) -> TestResult<Got> {
        let body = body_of(set, &self.token(subject)?);
        self.send_as(caller, body.to_string()).await
    }

    async fn as_checker(&self, body: impl Into<Body>) -> TestResult<Got> {
        self.send_as("billing", body).await
    }

    async fn floor(&self, caller: &str, revision: Value) -> TestResult<Got> {
        let body = with(
            body_of("file:x#viewer", &self.token("bob")?),
            json!({ "revision": revision }),
        )?;
        self.send_as(caller, body.to_string()).await
    }
}

fn assert_error(got: &Got, status: StatusCode, code: &str, error: &str) {
    assert_eq!(got.status, status, "{}", got.text);
    assert_eq!(got.code(), code, "{}", got.text);
    assert_eq!(got.error(), error);
    let members = got.body.as_object().map(serde_json::Map::len);
    assert_eq!(members, Some(3), "{}", got.text);
    assert!(got.body.get("request_id").is_some_and(Value::is_string));
    assert_eq!(got.header(header::CACHE_CONTROL), Some("no-store"));
    assert_eq!(got.header(header::CONTENT_TYPE), Some("application/json"));
}

#[tokio::test]
async fn a_verdict_is_a_200_and_has_an_event() -> TestResult {
    let rig = rig()?;
    for (number, subject, verdict) in [(1, "bob", "member"), (2, "alice", "not_member")] {
        let got = rig.ask("billing", "file:x#viewer", subject).await?;
        assert_eq!(got.status, StatusCode::OK, "{}", got.text);
        let id = format!("sungma-{number}");
        let expected = json!({ "request_id": id, "verdict": verdict, "revision": "10" });
        assert_eq!(got.body, expected);
        assert_eq!(got.header(header::CACHE_CONTROL), Some("no-store"));
        assert_eq!(got.header(header::CONTENT_TYPE), Some("application/json"));
        assert_eq!(got.header(header::WWW_AUTHENTICATE), None);
    }
    let kept = rig.events.kept();
    let first = kept.first().map(|event| &event.data.request);
    let received = rig.clock.now();
    assert_eq!(
        first.map(|request| (request.id.0.as_str(), request.received_at)),
        Some(("sungma-1", received))
    );
    let caller = first.map(|request| &request.caller);
    assert_eq!(
        caller.map(|caller| (caller.identity.as_str(), caller.client_id.0.as_str())),
        Some(("billing", "billing-client"))
    );
    assert_eq!(kept.len(), 2);
    Ok(())
}

#[tokio::test]
async fn e41_a_request_without_a_valid_bearer_token_is_a_401() -> TestResult {
    let rig = rig()?;
    let valid = rig.token("billing")?;
    let sign =
        |changes: Value| -> TestResult<String> { rig.signer.sign(&with(claims(), changes)?) };
    let stranger = Signer::new("k1")?.sign(&claims())?;
    let id_token = rig.signer.sign_parts(
        &with(rig.signer.header(), json!({ "typ": "JWT" }))?,
        &claims().to_string(),
    )?;
    let body = body_of("file:x#viewer", &rig.token("bob")?).to_string();
    let tokens = [
        None,
        Some(String::new()),
        Some("nonsense".into()),
        Some(format!("{valid} more")),
        Some(sign(json!({ "exp": NOW - 301 }))?),
        Some(sign(json!({ "nbf": NOW + 301 }))?),
        Some(sign(json!({ "sub": null }))?),
        Some(sign(json!({ "client_id": null }))?),
        Some(sign(json!({ "aud": "other" }))?),
        Some(sign(json!({ "iss": "https://other.test" }))?),
        Some(stranger),
        Some(id_token),
    ];
    for token in &tokens {
        let mut request = post(token.as_deref(), body.clone())?;
        request
            .headers_mut()
            .insert("x-caller", HeaderValue::from_static("billing"));
        let got = rig.send(request).await?;
        assert_error(
            &got,
            StatusCode::UNAUTHORIZED,
            "invalid_bearer_token",
            "there is no valid bearer token",
        );
        assert_eq!(got.header(header::WWW_AUTHENTICATE), Some("Bearer"));
    }
    assert_eq!(rig.world.reads(), Vec::<&str>::new());
    assert_eq!(rig.events.kept(), []);
    Ok(())
}

#[tokio::test]
async fn one_bearer_header_is_read_whatever_the_case_of_its_scheme() -> TestResult {
    let rig = rig()?;
    let token = rig.token("billing")?;
    let body = body_of("file:x#viewer", &rig.token("bob")?).to_string();
    let asked = |values: Vec<HeaderValue>| -> TestResult<Request<Body>> {
        let mut request = post(None, body.clone())?;
        for value in values {
            request.headers_mut().append(header::AUTHORIZATION, value);
        }
        Ok(request)
    };
    let value = |text: String| HeaderValue::from_str(&text);
    for (text, status) in [
        (format!("bearer {token}"), StatusCode::OK),
        (format!("BEARER   {token}"), StatusCode::OK),
        (format!("Basic {token}"), StatusCode::UNAUTHORIZED),
        (format!("Bearer{token}"), StatusCode::UNAUTHORIZED),
        (token.clone(), StatusCode::UNAUTHORIZED),
    ] {
        let got = rig.send(asked(vec![value(text.clone())?])?).await?;
        assert_eq!(got.status, status, "{text}");
    }
    let bearer = value(format!("Bearer {token}"))?;
    let opaque = HeaderValue::from_bytes(b"Bearer \xff")?;
    for values in [
        vec![bearer.clone(), bearer.clone()],
        vec![bearer, opaque.clone()],
        vec![opaque],
    ] {
        let got = rig.send(asked(values)?).await?;
        assert_error(
            &got,
            StatusCode::UNAUTHORIZED,
            "invalid_bearer_token",
            "there is no valid bearer token",
        );
    }
    Ok(())
}

#[tokio::test]
async fn e59_a_token_that_cannot_be_checked_is_a_503() -> TestResult {
    let rig = rig()?;
    let unheld = Signer::new("k2")?.sign(&claims())?;
    let asked = body_of("file:x#viewer", &unheld).to_string();
    assert_eq!(
        rig.ask("billing", "file:x#viewer", "bob").await?.status,
        StatusCode::OK
    );
    rig.keys.fail();
    rig.clock.advance(Duration::from_secs(60));
    let bearer = rig.send(post(Some(&unheld), "nothing")?).await?;
    assert_error(
        &bearer,
        StatusCode::SERVICE_UNAVAILABLE,
        "unavailable",
        UNAVAILABLE,
    );
    assert_eq!(bearer.header(header::WWW_AUTHENTICATE), None);
    let subject = rig.as_checker(asked).await?;
    assert_error(
        &subject,
        StatusCode::SERVICE_UNAVAILABLE,
        "unavailable",
        UNAVAILABLE,
    );
    assert_eq!(rig.events.kept().len(), 1);
    Ok(())
}

#[tokio::test]
async fn the_first_check_that_fails_gives_the_status() -> TestResult {
    let rig = rig_of(files()?, FakeEvents::default(), limit(1, &[])?)?;
    let huge = "x".repeat(LARGEST);
    for _ in 0..3 {
        let got = rig.send(post(Some("nonsense"), huge.clone())?).await?;
        assert_eq!(got.status, StatusCode::UNAUTHORIZED);
    }
    assert_eq!(rig.as_checker("{").await?.status, StatusCode::BAD_REQUEST);
    for body in ["{", huge.as_str()] {
        let got = rig.as_checker(body.to_owned()).await?;
        assert_eq!(got.status, StatusCode::TOO_MANY_REQUESTS);
    }
    let next = || rig.clock.advance(Duration::from_secs(1));
    next();
    let got = rig.as_checker(huge).await?;
    assert_error(
        &got,
        StatusCode::PAYLOAD_TOO_LARGE,
        "request_too_large",
        "the request is too large",
    );
    for (caller, body) in [
        ("mallory", "{".to_owned()),
        ("alice", body_of("file:x#viewer", "nonsense").to_string()),
    ] {
        next();
        let got = rig.send_as(caller, body).await?;
        assert_eq!(got.status, StatusCode::BAD_REQUEST, "{caller}");
    }
    next();
    let got = rig.floor("mallory", json!("11")).await?;
    assert_error(&got, StatusCode::FORBIDDEN, "not_a_checker", FORBIDDEN);
    next();
    let got = rig.floor("billing", json!("11")).await?;
    assert_error(
        &got,
        StatusCode::SERVICE_UNAVAILABLE,
        "floor_ahead",
        FLOOR_AHEAD,
    );
    Ok(())
}

#[tokio::test]
async fn e43_e44_a_subject_is_named_by_its_token_alone() -> TestResult {
    let rig = rig()?;
    for (body, error) in [
        (
            json!({ "set": "file:x#viewer", "subject": "bob" }),
            "the body has an unknown field",
        ),
        (
            json!({ "set": "file:x#viewer" }),
            "subject_token is missing or not a string",
        ),
    ] {
        let got = rig.as_checker(body.to_string()).await?;
        assert_error(
            &got,
            StatusCode::BAD_REQUEST,
            "malformed_request",
            &format!("the request is malformed: {error}"),
        );
    }
    let got = rig
        .as_checker(body_of("file:x#viewer", "bob").to_string())
        .await?;
    assert_error(
        &got,
        StatusCode::BAD_REQUEST,
        "invalid_subject_token",
        "subject_token isn't valid: the token is malformed",
    );
    assert_eq!(rig.events.kept(), []);
    Ok(())
}

#[tokio::test]
async fn e45_somebody_elses_token_asks_as_them() -> TestResult {
    let rig = rig()?;
    let bob = rig.token("bob")?;
    let body = body_of("file:x#viewer", &bob).to_string();
    let got = rig.send(post(Some(&bob), body)?).await?;
    assert_error(&got, StatusCode::FORBIDDEN, "not_a_checker", FORBIDDEN);
    let kept = rig.events.kept();
    let caller = kept
        .first()
        .map(|event| event.data.request.caller.identity.as_str());
    assert_eq!(caller, Some("bob"));
    Ok(())
}

#[tokio::test]
async fn e56_a_relation_name_of_65_bytes_reads_nothing() -> TestResult {
    let rig = rig()?;
    let set = format!("file:x#{}", "r".repeat(65));
    let got = rig.ask("billing", &set, "bob").await?;
    assert_eq!(got.status, StatusCode::BAD_REQUEST);
    assert_eq!(rig.world.reads(), Vec::<&str>::new());
    Ok(())
}

#[tokio::test]
async fn one_token_for_both_parts_is_validated_once() -> TestResult {
    let rig = rig()?;
    let billing = rig.token("billing")?;
    let slow = |subject: &str| {
        let body = Bytes::from(body_of("file:x#viewer", subject).to_string());
        let clock = rig.clock.clone();
        Body::from_stream(stream::once(async move {
            clock.advance(Duration::from_secs(1000));
            Ok::<_, Infallible>(body)
        }))
    };
    let got = rig.send(post(Some(&billing), slow(&billing))?).await?;
    assert_eq!(
        got.body.get("verdict"),
        Some(&json!("not_member")),
        "{}",
        got.text
    );
    rig.clock.step_back(Duration::from_secs(1000));
    let other = rig.signer.sign(&with(claims(), json!({ "sub": "bob" }))?)?;
    let got = rig.send(post(Some(&billing), slow(&other))?).await?;
    assert_error(
        &got,
        StatusCode::BAD_REQUEST,
        "invalid_subject_token",
        "subject_token isn't valid: the token has expired",
    );
    let kept = rig.events.kept();
    let subject = kept
        .first()
        .map(|event| &event.data.request.question.subject);
    assert!(
        matches!(subject, Some(NamedSubject::Identity(identity)) if identity.as_str() == "billing")
    );
    Ok(())
}

fn padded(rig: &Rig, total: usize, uri: &str, header_padding: usize) -> TestResult<Request<Body>> {
    let mut body = body_of("file:x#viewer", &rig.token("bob")?).to_string();
    let mut request = post(Some(&rig.token("billing")?), Body::empty())?;
    *request.uri_mut() = uri.parse()?;
    request
        .headers_mut()
        .insert("x-pad", HeaderValue::from_str(&"p".repeat(header_padding))?);
    let used = size(&request, body.len());
    body.push_str(&" ".repeat(total.checked_sub(used).ok_or("already past the total")?));
    assert_eq!(size(&request, body.len()), total);
    *request.body_mut() = body.into();
    Ok(request)
}

#[tokio::test]
async fn the_whole_request_is_at_most_16_384_bytes() -> TestResult {
    let rig = rig()?;
    for (uri, padding) in [
        ("/check", 0),
        ("/check", 9000),
        ("/check?with=a-query", 100),
    ] {
        let got = rig.send(padded(&rig, LARGEST, uri, padding)?).await?;
        assert_eq!(got.status, StatusCode::OK, "{uri} {padding}: {}", got.text);
        let got = rig.send(padded(&rig, LARGEST + 1, uri, padding)?).await?;
        assert_error(
            &got,
            StatusCode::PAYLOAD_TOO_LARGE,
            "request_too_large",
            "the request is too large",
        );
    }
    let mut request = post(Some(&rig.token("billing")?), Body::empty())?;
    request
        .headers_mut()
        .insert("x-pad", HeaderValue::from_static(""));
    let padding = LARGEST - size(&request, 0);
    for (padding, status) in [
        (padding, StatusCode::BAD_REQUEST),
        (padding + 1, StatusCode::PAYLOAD_TOO_LARGE),
    ] {
        let mut request = post(Some(&rig.token("billing")?), Body::empty())?;
        request
            .headers_mut()
            .insert("x-pad", HeaderValue::from_str(&"p".repeat(padding))?);
        assert_eq!(rig.send(request).await?.status, status);
    }
    Ok(())
}

#[tokio::test]
async fn no_more_of_a_body_is_read_than_the_limit() -> TestResult {
    let rig = rig()?;
    let read = Arc::new(AtomicUsize::new(0));
    let counted = Arc::clone(&read);
    let endless = stream::repeat_with(move || {
        counted.fetch_add(1, Ordering::Relaxed);
        Ok::<_, Infallible>(Bytes::from_static(&[b' '; 1024]))
    });
    let got = rig.as_checker(Body::from_stream(endless)).await?;
    assert_eq!(got.status, StatusCode::PAYLOAD_TOO_LARGE);
    assert_eq!(read.load(Ordering::Relaxed), 16);
    Ok(())
}

#[tokio::test]
async fn a_body_that_cannot_be_read_is_a_400() -> TestResult {
    let rig = rig()?;
    let broken = stream::iter([Err::<Bytes, _>(std::io::Error::other("secret cause"))]);
    let got = rig.as_checker(Body::from_stream(broken)).await?;
    assert_error(
        &got,
        StatusCode::BAD_REQUEST,
        "malformed_request",
        "the request is malformed: the body could not be read",
    );
    Ok(())
}

#[tokio::test]
async fn the_content_type_is_application_json() -> TestResult {
    let rig = rig()?;
    let body = body_of("file:x#viewer", &rig.token("bob")?).to_string();
    for (types, taken) in [
        (vec!["application/json"], true),
        (vec!["Application/JSON"], true),
        (vec!["application/json; charset=utf-8"], true),
        (vec!["application/json ;charset=utf-8"], true),
        (vec![], false),
        (vec!["text/plain"], false),
        (vec!["application/jsonp"], false),
        (vec!["application/json", "application/json"], false),
        (vec!["application/json", "text/plain"], false),
    ] {
        let mut request = post(Some(&rig.token("billing")?), body.clone())?;
        request.headers_mut().remove(header::CONTENT_TYPE);
        for value in &types {
            request
                .headers_mut()
                .append(header::CONTENT_TYPE, HeaderValue::from_str(value)?);
        }
        let got = rig.send(request).await?;
        if taken {
            assert_eq!(got.status, StatusCode::OK, "{types:?}");
        } else {
            assert_error(
                &got,
                StatusCode::BAD_REQUEST,
                "malformed_request",
                "the request is malformed: the content type is not application/json",
            );
        }
    }
    Ok(())
}

#[tokio::test]
async fn a_body_is_one_object_with_the_fields_once() -> TestResult {
    let rig = rig()?;
    let object = "the body is not one JSON object that gives each field once";
    let unknown = "the body has an unknown field";
    let no_set = "set is missing or not a string";
    let no_token = "subject_token is missing or not a string";
    for (body, error) in [
        ("", object),
        ("{", object),
        ("null", object),
        ("[]", object),
        (r#"["file:x#viewer", "sent-token"]"#, object),
        (r#"{"set":"a","subject_token":"b"} {}"#, object),
        ("\u{feff}{}", object),
        (r#"{"set":"a","set":"a","subject_token":"b"}"#, object),
        (
            r#"{"set":"a","subject_token":"b","subject_token":"b"}"#,
            object,
        ),
        (r#"{"revision":"1","revision":"1"}"#, object),
        (r#"{"set":"a","subject_token":"b","sent-field":1}"#, unknown),
        (r#"{"Set":"a","subject_token":"b"}"#, unknown),
        (r#"{"subject_token":"b"}"#, no_set),
        (r#"{"set":null,"subject_token":"b"}"#, no_set),
        (r#"{"set":1,"subject_token":"b"}"#, no_set),
        (r#"{"set":"a","subject_token":null}"#, no_token),
        (r#"{"set":"a","subject_token":["b"]}"#, no_token),
    ] {
        let got = rig.as_checker(body).await?;
        assert_error(
            &got,
            StatusCode::BAD_REQUEST,
            "malformed_request",
            &format!("the request is malformed: {error}"),
        );
    }
    assert_eq!(rig.events.kept(), []);
    Ok(())
}

#[tokio::test]
async fn a_set_keeps_to_the_grammar_and_the_limits() -> TestResult {
    let rig = rig()?;
    let subject = rig.token("bob")?;
    let form = "set is not namespace:id#relation";
    let namespace = "the namespace name in set breaks the grammar or its limit";
    let id = "the resource id in set breaks the grammar or its limit";
    let relation = "the relation name in set breaks the grammar or its limit";
    let long = |byte: &str, length: usize| byte.repeat(length);
    let refused = [
        ("filex#viewer".to_owned(), form),
        ("file:x".to_owned(), form),
        ("file#x:viewer".to_owned(), form),
        (":x#viewer".to_owned(), namespace),
        ("1file:x#viewer".to_owned(), namespace),
        ("fi-le:x#viewer".to_owned(), namespace),
        ("fi le:x#viewer".to_owned(), namespace),
        ("fïle:x#viewer".to_owned(), namespace),
        (".file:x#viewer".to_owned(), namespace),
        ("file.:x#viewer".to_owned(), namespace),
        ("a..b:x#viewer".to_owned(), namespace),
        ("a.1b:x#viewer".to_owned(), namespace),
        ("this:x#viewer".to_owned(), namespace),
        ("a.This:x#viewer".to_owned(), namespace),
        (format!("{}:x#viewer", long("n", 257)), namespace),
        ("file:#viewer".to_owned(), id),
        ("file:a b#viewer".to_owned(), id),
        ("file:é#viewer".to_owned(), id),
        ("file:a\u{7f}#viewer".to_owned(), id),
        (format!("file:{}#viewer", long("i", 513)), id),
        ("file:x#".to_owned(), relation),
        ("file:x#1viewer".to_owned(), relation),
        ("file:x#view.er".to_owned(), relation),
        ("file:x#view:er".to_owned(), relation),
        ("file:x#this".to_owned(), relation),
        ("file:x#NameSpace".to_owned(), relation),
        ("file:x#theory".to_owned(), relation),
        (format!("file:x#{}", long("r", 65)), relation),
    ];
    for (set, error) in refused {
        let got = rig.as_checker(body_of(&set, &subject).to_string()).await?;
        assert_error(
            &got,
            StatusCode::BAD_REQUEST,
            "malformed_request",
            &format!("the request is malformed: {error}"),
        );
    }
    let taken = [
        "_f9:x#viewer".to_owned(),
        "sungma.check:x#viewer".to_owned(),
        "theory.namespace:x#viewer".to_owned(),
        "thistle:x#_v9".to_owned(),
        "file:!~:#@/#viewer".to_owned(),
        "file:x#theory_of".to_owned(),
        format!("{}:x#viewer", long("n", 256)),
        format!("file:{}#viewer", long("i", 512)),
        format!("file:x#{}", long("r", 64)),
    ];
    for set in taken {
        let got = rig.as_checker(body_of(&set, &subject).to_string()).await?;
        assert!(
            matches!(got.status, StatusCode::OK | StatusCode::FORBIDDEN),
            "{set}: {}",
            got.text
        );
    }
    let kept = rig.events.kept();
    let split = kept
        .iter()
        .map(|event| &event.data.request.question.set)
        .find(|set| set.relation.as_str() == "viewer" && set.resource.id.as_str().starts_with('!'));
    assert_eq!(split.map(|set| set.resource.id.as_str()), Some("!~:#@/"));
    Ok(())
}

#[tokio::test]
async fn a_revision_is_a_decimal_string_for_a_u64() -> TestResult {
    let rig = rig()?;
    for (revision, status) in [
        (json!("0"), StatusCode::OK),
        (json!("10"), StatusCode::OK),
        (json!("007"), StatusCode::OK),
        (json!("11"), StatusCode::SERVICE_UNAVAILABLE),
        (
            json!("18446744073709551615"),
            StatusCode::SERVICE_UNAVAILABLE,
        ),
    ] {
        let got = rig.floor("billing", revision.clone()).await?;
        assert_eq!(got.status, status, "{revision}");
        if status != StatusCode::OK {
            assert_error(&got, status, "floor_ahead", FLOOR_AHEAD);
        }
    }
    let last = rig.events.kept().pop();
    assert_eq!(
        last.and_then(|event| event.data.request.question.floor),
        Some(sungma_check::Revision(u64::MAX))
    );
    for revision in [
        json!("18446744073709551616"),
        json!("+1"),
        json!("-1"),
        json!(""),
        json!(" 1"),
        json!("1.0"),
        json!(1),
        json!(false),
    ] {
        let got = rig.floor("billing", revision).await?;
        assert_error(
            &got,
            StatusCode::BAD_REQUEST,
            "malformed_request",
            "the request is malformed: revision is not a revision token",
        );
    }
    let body = format!(
        r#"{{"set":"file:x#viewer","subject_token":"{}","revision":null}}"#,
        rig.token("bob")?
    );
    assert_eq!(rig.as_checker(body).await?.status, StatusCode::BAD_REQUEST);
    Ok(())
}

#[tokio::test]
async fn an_error_echoes_nothing_that_was_sent() -> TestResult {
    let world = files()?.fail_facts(set("file", "x", "viewer"), garbled());
    let rig = rig_over(world)?;
    let caller = rig.token("billing")?;
    let bob = rig.token("bob")?;
    for body in [
        body_of("sent-set:x#viewer", &bob).to_string(),
        body_of("file:sent-id#", &bob).to_string(),
        body_of("file:x#viewer", "sent-token").to_string(),
        body_of("file:x#viewer", &bob).to_string(),
        json!({ "sent-field": "sent-value" }).to_string(),
        "sent-body".into(),
    ] {
        let got = rig.send(post(Some(&caller), body)?).await?;
        assert!(got.status != StatusCode::OK);
        for sent in ["sent", &caller, &bob, "billing-client", "bob", "garbled"] {
            assert!(!got.text.contains(sent));
        }
    }
    Ok(())
}

#[tokio::test]
async fn an_error_from_either_check_or_the_record_says_whether_to_retry() -> TestResult {
    for (error, status, code, text) in [
        (
            garbled(),
            StatusCode::INTERNAL_SERVER_ERROR,
            "failed",
            FAILED,
        ),
        (
            down(),
            StatusCode::SERVICE_UNAVAILABLE,
            "unavailable",
            UNAVAILABLE,
        ),
    ] {
        for (unread, floor) in [
            (set("file", "x", "viewer"), "10"),
            (checkers("file/viewer@1"), "11"),
        ] {
            let rig = rig_over(files()?.fail_facts(unread, error.clone()))?;
            let got = rig.floor("billing", json!(floor)).await?;
            assert_error(&got, status, code, text);
        }
    }
    let rig = rig_of(files()?, FakeEvents::new(Mode::Fails), limit(10, &[])?)?;
    for got in [
        rig.ask("billing", "file:x#viewer", "bob").await?,
        rig.floor("billing", json!("11")).await?,
    ] {
        assert_error(
            &got,
            StatusCode::SERVICE_UNAVAILABLE,
            "unavailable",
            UNAVAILABLE,
        );
    }
    Ok(())
}

#[tokio::test]
async fn a_panic_while_answering_is_a_500() -> TestResult {
    let rig = rig_of(files()?, Panics, limit(10, &[])?)?;
    let got = rig.ask("billing", "file:x#viewer", "bob").await?;
    assert_error(&got, StatusCode::INTERNAL_SERVER_ERROR, "failed", FAILED);
    Ok(())
}

#[derive(Clone)]
struct Slow {
    waiting: Arc<watch::Sender<bool>>,
    open: Arc<watch::Sender<bool>>,
    recorded: Arc<watch::Sender<bool>>,
}

impl EventStore<RequestRecord> for Slow {
    async fn record(&self, _: &Event<RequestRecord>) -> Result<(), Unrecorded> {
        self.waiting.send_replace(true);
        drop(self.open.subscribe().wait_for(|open| *open).await);
        self.recorded.send_replace(true);
        Ok(())
    }
}

#[tokio::test]
async fn a_request_whose_caller_goes_away_is_still_recorded() -> TestResult {
    let flag = || Arc::new(watch::Sender::new(false));
    let store = Slow {
        waiting: flag(),
        open: flag(),
        recorded: flag(),
    };
    let rig = rig_of(files()?, store.clone(), limit(10, &[])?)?;
    let mut waiting = store.waiting.subscribe();
    let mut recorded = store.recorded.subscribe();
    tokio::select! {
        got = rig.ask("billing", "file:x#viewer", "bob") => {
            return Err(format!("answered: {}", got?.text).into());
        }
        held = waiting.wait_for(|waiting| *waiting) => {
            held?;
        }
    }
    store.open.send_replace(true);
    tokio::time::timeout(Duration::from_secs(10), recorded.wait_for(|done| *done)).await??;
    Ok(())
}

#[tokio::test]
async fn a_trace_id_is_taken_from_a_traceparent_or_made() -> TestResult {
    let rig = rig()?;
    let trace = "4bf92f3577b34da6a3ce929d0e0e4736";
    let given = TraceId(0x4bf9_2f35_77b3_4da6_a3ce_929d_0e0e_4736);
    let parent = "00f067aa0ba902b7";
    let whole = format!("00-{trace}-{parent}-01");
    let zeros = "0".repeat(32);
    let cases = [
        (vec![whole.clone()], given),
        (vec![format!("01-{trace}-{parent}-01")], given),
        (vec![format!("fe-{trace}-{parent}-01-more")], given),
        (vec![], NEW_TRACE),
        (vec![format!("{whole}-more")], NEW_TRACE),
        (vec![format!("{whole}0")], NEW_TRACE),
        (vec![format!("ff-{trace}-{parent}-01")], NEW_TRACE),
        (vec![format!("00-{zeros}-{parent}-01")], NEW_TRACE),
        (vec![format!("00-{trace}-0000000000000000-01")], NEW_TRACE),
        (vec![whole.to_uppercase()], NEW_TRACE),
        (
            vec![format!("00-{}-{parent}-01", trace.to_uppercase())],
            NEW_TRACE,
        ),
        (vec![format!("0-{trace}-{parent}-01")], NEW_TRACE),
        (
            vec![format!("00-{}-{parent}-01", "a".repeat(31))],
            NEW_TRACE,
        ),
        (
            vec![format!("00-{}-{parent}-01", "a".repeat(33))],
            NEW_TRACE,
        ),
        (vec![format!("00-{trace}-{parent}1-01")], NEW_TRACE),
        (vec![format!("00-{trace}-{parent}-1")], NEW_TRACE),
        (vec![format!("00-{trace}-{parent}-+1")], NEW_TRACE),
        (vec![format!("00-{trace}-{parent}")], NEW_TRACE),
        (vec!["00".to_owned()], NEW_TRACE),
        (vec![whole.clone(), whole.clone()], NEW_TRACE),
    ];
    for (values, expected) in cases {
        let body = body_of("file:x#viewer", &rig.token("bob")?).to_string();
        let mut request = post(Some(&rig.token("billing")?), body)?;
        for value in &values {
            request
                .headers_mut()
                .append("traceparent", HeaderValue::from_str(value)?);
        }
        assert_eq!(rig.send(request).await?.status, StatusCode::OK);
        let last = rig.events.kept().pop();
        assert_eq!(
            last.map(|event| event.envelope.trace_id),
            Some(expected),
            "{values:?}"
        );
    }
    Ok(())
}

#[test]
fn a_random_trace_id_is_new_each_time_and_never_all_zero() {
    let first = RandomTraceIds.next();
    let second = RandomTraceIds.next();
    assert_ne!(first, second);
    assert!(first.0 > 1 && second.0 > 1);
}

#[tokio::test]
async fn e55_a_caller_over_its_limit_gets_a_429_and_nothing_else_is_done() -> TestResult {
    let rig = rig_of(files()?, FakeEvents::default(), limit(100, &[])?)?;
    let billing = rig.token("billing")?;
    for _ in 0..100 {
        let got = rig.send(post(Some(&billing), "{")?).await?;
        assert_eq!(got.status, StatusCode::BAD_REQUEST);
    }
    let read = Arc::new(AtomicUsize::new(0));
    for _ in 0..50 {
        let counted = Arc::clone(&read);
        let unread = stream::repeat_with(move || {
            counted.fetch_add(1, Ordering::Relaxed);
            Ok::<_, Infallible>(Bytes::from_static(b"{"))
        });
        let got = rig
            .send(post(Some(&billing), Body::from_stream(unread))?)
            .await?;
        assert_eq!(got.status, StatusCode::TOO_MANY_REQUESTS);
        assert_eq!(
            got.body,
            json!({ "code": "rate_limited", "error": "the caller is over its rate limit" })
        );
        assert_eq!(got.header(header::RETRY_AFTER), Some("1"));
        assert_eq!(got.header(header::CACHE_CONTROL), Some("no-store"));
        assert_eq!(got.header(header::CONTENT_TYPE), Some("application/json"));
    }
    assert_eq!(read.load(Ordering::Relaxed), 0);
    assert_eq!(rig.events.kept(), []);
    let other = rig.ask("alice", "file:x#viewer", "bob").await?;
    assert_eq!(other.status, StatusCode::FORBIDDEN);
    Ok(())
}

#[tokio::test]
async fn the_limit_is_counted_by_client_id() -> TestResult {
    let rig = rig_of(files()?, FakeEvents::default(), limit(1, &[("shared", 2)])?)?;
    let token = |sub: &str| {
        let claims = with(claims(), json!({ "sub": sub, "client_id": "shared" }))?;
        rig.signer.sign(&claims)
    };
    for (sub, status) in [
        ("billing", StatusCode::BAD_REQUEST),
        ("alice", StatusCode::BAD_REQUEST),
        ("bob", StatusCode::TOO_MANY_REQUESTS),
    ] {
        let got = rig.send(post(Some(&token(sub)?), "{")?).await?;
        assert_eq!(got.status, status, "{sub}");
    }
    Ok(())
}

fn limiter(rate: RateLimit) -> (Limiter<ManualClock>, ManualClock) {
    let clock = ManualClock::default();
    (Limiter::new(rate, clock.clone()), clock)
}

fn taken(limiter: &Limiter<ManualClock>, client: &str, requests: usize) -> usize {
    let client = ClientId(client.into());
    (0..requests).filter(|_| limiter.take(&client)).count()
}

#[test]
fn a_limit_takes_a_second_of_requests_at_once_and_then_one_at_its_pace() -> TestResult {
    let (limiter, clock) = limiter(limit(100, &[("batch", 3)])?);
    assert_eq!(taken(&limiter, "billing", 150), 100);
    assert_eq!(taken(&limiter, "batch", 10), 3);
    assert_eq!(taken(&limiter, "alice", 101), 100);
    clock.advance(Duration::from_millis(9));
    assert_eq!(taken(&limiter, "billing", 1), 0);
    clock.advance(Duration::from_millis(1));
    assert_eq!(taken(&limiter, "billing", 2), 1);
    clock.advance(Duration::from_millis(50));
    assert_eq!(taken(&limiter, "billing", 20), 5);
    clock.advance(Duration::from_secs(3600));
    assert_eq!(taken(&limiter, "billing", 150), 100);
    assert_eq!(taken(&limiter, "batch", 10), 3);
    Ok(())
}

#[test]
fn a_clock_that_steps_back_does_not_shut_a_caller_out() -> TestResult {
    let (limiter, clock) = limiter(limit(2, &[])?);
    clock.advance(Duration::from_secs(3600));
    assert_eq!(taken(&limiter, "billing", 3), 2);
    clock.step_back(Duration::from_secs(3600));
    assert_eq!(taken(&limiter, "billing", 3), 2);
    Ok(())
}

#[test]
fn a_caller_that_has_its_whole_limit_again_is_forgotten() -> TestResult {
    let (limiter, clock) = limiter(limit(1, &[])?);
    let clients = |from: usize, to: usize| {
        for client in from..to {
            assert_eq!(taken(&limiter, &client.to_string(), 1), 1);
        }
    };
    clients(0, 1024);
    assert_eq!(limiter.tracked(), 1024);
    clock.advance(Duration::from_secs(1));
    assert_eq!(limiter.tracked(), 1024);
    clients(1024, 1025);
    assert_eq!(limiter.tracked(), 1);
    clients(1025, 2049);
    assert_eq!(limiter.tracked(), 1025);
    clock.advance(Duration::from_secs(1));
    clients(3000, 4025);
    assert_eq!(limiter.tracked(), 2050);
    clients(4025, 4026);
    assert_eq!(limiter.tracked(), 1026);
    Ok(())
}

#[tokio::test]
async fn only_post_check_is_served() -> TestResult {
    let rig = rig()?;
    for (method, uri, status) in [
        ("GET", "/check", StatusCode::METHOD_NOT_ALLOWED),
        ("PUT", "/check", StatusCode::METHOD_NOT_ALLOWED),
        ("POST", "/other", StatusCode::NOT_FOUND),
    ] {
        let request = Request::builder()
            .method(method)
            .uri(uri)
            .body(Body::empty())?;
        let got = rig.send(request).await?;
        assert_eq!(got.status, status, "{method} {uri}");
        assert_eq!(got.header(header::CACHE_CONTROL), Some("no-store"));
    }
    Ok(())
}

async fn over_a_socket(router: Router, request: Vec<u8>) -> TestResult<String> {
    let listener = TcpListener::bind("127.0.0.1:0").await?;
    let address = listener.local_addr()?;
    let server = tokio::spawn(async move { axum::serve(listener, router).await });
    let mut stream = TcpStream::connect(address).await?;
    stream.write_all(&request).await?;
    let mut response = Vec::new();
    stream.read_to_end(&mut response).await?;
    server.abort();
    Ok(String::from_utf8(response)?)
}

#[tokio::test]
async fn the_limit_holds_for_the_bytes_of_a_request_on_a_socket() -> TestResult {
    let rig = rig()?;
    for (total, status) in [
        (LARGEST, "HTTP/1.1 200 OK"),
        (LARGEST + 1, "HTTP/1.1 413 Payload Too Large"),
    ] {
        let mut body = body_of("file:x#viewer", &rig.token("bob")?).to_string();
        let head = |length: usize| -> TestResult<String> {
            Ok(format!(
                "POST /check HTTP/1.1\r\nhost: check\r\nconnection: close\r\n\
                 authorization: Bearer {}\r\ncontent-type: application/json\r\n\
                 content-length: {length}\r\n\r\n",
                rig.token("billing")?
            ))
        };
        let length = total - head(10_000)?.len();
        body.push_str(&" ".repeat(length - body.len()));
        let request = format!("{}{body}", head(body.len())?).into_bytes();
        assert_eq!(request.len(), total);
        let answered = over_a_socket(rig.router.clone(), request);
        let response = tokio::time::timeout(Duration::from_secs(10), answered).await??;
        assert!(response.starts_with(status), "{response}");
    }
    Ok(())
}

#[test]
fn every_body_gets_a_status_of_the_specification() -> TestResult {
    let runtime = Builder::new_current_thread().enable_all().build()?;
    let rig = rig()?;
    let billing = rig.token("billing")?;
    let bob = rig.token("bob")?;
    let text = prop_oneof![
        Just("file:x#viewer".to_owned()),
        Just("10".to_owned()),
        Just(bob.clone()),
        "[a-z.:#0-9]{0,20}",
        ".{0,20}",
    ];
    let value = prop_oneof![
        Just(Value::Null),
        any::<i64>().prop_map(Value::from),
        text.prop_map(Value::from),
    ];
    let name = prop_oneof![
        Just("set".to_owned()),
        Just("subject_token".to_owned()),
        Just("revision".to_owned()),
        "[a-z]{0,8}",
    ];
    let object = prop::collection::vec((name, value), 0..5).prop_map(|members| {
        let members: Vec<_> = members
            .into_iter()
            .map(|(name, value)| format!("{}:{value}", Value::from(name)))
            .collect();
        format!("{{{}}}", members.join(",")).into_bytes()
    });
    let body = prop_oneof![prop::collection::vec(any::<u8>(), 0..200), object];
    let mut runner = TestRunner::new(Config::with_cases(512));
    runner.run(&body, |body| {
        rig.clock.advance(Duration::from_secs(1));
        let got = runtime.block_on(async { rig.send(post(Some(&billing), body)?).await });
        let status = got
            .map_err(|error| TestCaseError::fail(error.to_string()))?
            .status;
        prop_assert!(
            [200, 400, 403, 413, 500, 503].contains(&status.as_u16()),
            "{status}"
        );
        Ok(())
    })?;
    Ok(())
}
