mod common;
mod issuer;
mod written;

use std::{convert::Infallible, net::SocketAddr, num::NonZeroU32, sync::Arc, time::Duration};

use axum::{
    Router,
    body::{Body, Bytes, to_bytes},
    extract::ConnectInfo,
    http::{HeaderName, HeaderValue, Request, StatusCode},
};
use common::{
    Captured, Fixed, Ids, Mode, Numbered, WAIT, World, body_of, files, node_1, post, refusals_over,
};
use futures_util::stream;
use issuer::{
    AUDIENCE, FakeKeys, ISSUER, ManualClock, NOW, Signer, TestResult, claims, settle, with,
};
use serde_json::{Value, json};
use sungma_check_service::{
    Refusals,
    eventing::Recorder,
    http::{Limiter, Sources, router},
    settings::RateLimit,
    tokens::{Settings, Validator},
};
use tokio::{
    io::{AsyncReadExt, AsyncWriteExt},
    net::{TcpListener, TcpStream},
    task::JoinSet,
    time::{Instant, sleep},
};
use tower::ServiceExt;
use written::at;

const INTERVAL: Duration = Duration::from_secs(60);
const PEER: &str = "192.0.2.1:5000";
const ADDRESS: &str = "x-forwarded-for";
const STARTED: &str = "2027-01-15T08:00:00Z";
const ROOM: usize = 16;

struct Made {
    addresses: u32,
    events: u32,
    rate: u32,
    header: Option<&'static str>,
    world: World,
}

fn made() -> TestResult<Made> {
    Ok(Made {
        addresses: 1000,
        events: 1000,
        rate: 1000,
        header: Some(ADDRESS),
        world: files()?,
    })
}

struct Rig {
    router: Router,
    answers: Captured,
    refused: Captured,
    refusals: Arc<Refusals<Captured, ManualClock, Numbered, Fixed>>,
    keys: FakeKeys,
    clock: ManualClock,
    signer: Signer,
}

impl Made {
    fn rig(self) -> TestResult<Rig> {
        let signer = Signer::new("k1")?;
        let keys = FakeKeys::new(&[&signer]);
        let clock = ManualClock::default();
        let settings = Settings::new(ISSUER.into(), AUDIENCE.into());
        let validator = Validator::new(settings, keys.clone(), clock.clone());
        let numbered = Numbered::default();
        let answers = Captured::default();
        let recorder = Recorder::new(
            answers.clone(),
            clock.clone(),
            numbered.clone(),
            node_1(),
            WAIT,
        );
        let service = self.world.serve_with(Arc::new(recorder));
        let (events, refusals) = refusals_over(
            clock.clone(),
            clock.clone(),
            numbered,
            self.addresses,
            self.events,
        );
        let rate_limit = RateLimit {
            requests_per_second: NonZeroU32::new(self.rate).ok_or("a rate of zero")?,
            clients: [].into(),
        };
        let sources = Sources {
            clock: clock.clone(),
            ids: Ids::default(),
            trace_ids: Fixed,
        };
        let header = self.header.map(HeaderName::from_static);
        let router = router(
            Arc::new(service),
            Arc::new(validator),
            Arc::new(Limiter::new(rate_limit, clock.clone())),
            Arc::clone(&refusals),
            header,
            Duration::from_secs(10),
            sources,
        );
        Ok(Rig {
            router,
            answers,
            refused: events,
            refusals,
            keys,
            clock,
            signer,
        })
    }
}

fn rig() -> TestResult<Rig> {
    made()?.rig()
}

fn from(address: &str, bearer: Option<&str>) -> TestResult<Request<Body>> {
    let mut request = post(bearer, "sent-body")?;
    request
        .headers_mut()
        .insert(ADDRESS, HeaderValue::from_str(address)?);
    Ok(request)
}

async fn send(router: Router, request: Request<Body>) -> TestResult<(StatusCode, Value)> {
    let response = router.oneshot(request).await?;
    let status = response.status();
    let bytes = to_bytes(response.into_body(), usize::MAX).await?;
    Ok((status, serde_json::from_slice(&bytes)?))
}

impl Rig {
    fn sign(&self, changes: Value) -> TestResult<String> {
        self.signer.sign(&with(claims(), changes)?)
    }

    fn token(&self, sub: &str) -> TestResult<String> {
        self.signer.token(sub)
    }

    async fn send(&self, request: Request<Body>) -> TestResult<StatusCode> {
        Ok(send(self.router.clone(), request).await?.0)
    }

    async fn send_as(&self, caller: &str, body: impl Into<Body>) -> TestResult<StatusCode> {
        self.send(post(Some(&self.token(caller)?), body)?).await
    }

    async fn ask(&self) -> TestResult<StatusCode> {
        let body = body_of("file:x#viewer", &self.token("bob")?);
        self.send_as("billing", body.to_string()).await
    }

    async fn send_without_token(&self, times: usize) -> TestResult {
        for _ in 0..times {
            let status = self.send(from("203.0.113.7", None)?).await?;
            assert_eq!(status, StatusCode::UNAUTHORIZED);
        }
        Ok(())
    }

    async fn send_at_once(&self, times: usize) -> TestResult<Sent> {
        let mut sent = JoinSet::new();
        for _ in 0..times {
            sent.spawn(send(self.router.clone(), from("203.0.113.7", None)?));
        }
        settle().await;
        Ok(sent)
    }

    async fn counted(&self) -> TestResult<Value> {
        self.refused.take();
        self.refused.set(Mode::Records);
        self.refusals.record_counts().await;
        let mut kept = self.refused.take();
        assert!(kept.len() <= 1, "{kept:?}");
        Ok(kept
            .pop()
            .and_then(|event| event.get("data").cloned())
            .unwrap_or(Value::Null))
    }
}

type Sent = JoinSet<TestResult<(StatusCode, Value)>>;

async fn all_refused(sent: Sent) -> TestResult {
    for sent in sent.join_all().await {
        assert_eq!(sent?.0, StatusCode::UNAUTHORIZED);
    }
    Ok(())
}

fn limited_to(events: u32) -> TestResult<Rig> {
    Made { events, ..made()? }.rig()
}

fn missing(count: usize) -> Value {
    json!([{ "cause": "missing", "address": "203.0.113.7", "count": count }])
}

fn envelope(kind: &str, id: &str, run: &str, sequence: u64, data: Value) -> Value {
    json!({
        "id": id,
        "type": kind,
        "schema_version": 1,
        "source": {
            "service": "sungma-check-service",
            "version": env!("CARGO_PKG_VERSION"),
            "node": "node-1",
            "process": "process-1",
            "run": run,
        },
        "sequence": sequence,
        "time": STARTED,
        "trace_id": "00000000000000000000000000000007",
        "data": data,
    })
}

fn refused_request(id: &str, cause: &str) -> Value {
    json!({
        "request": {
            "id": id,
            "received_at": STARTED,
            "caller": { "identity": "billing", "client_id": "billing-client" },
        },
        "cause": cause,
    })
}

fn unauthenticated(id: &str, address: Value, cause: &str, identity: Value) -> Value {
    json!({
        "request": { "id": id, "received_at": STARTED, "address": address },
        "cause": cause,
        "identity": identity,
    })
}

#[tokio::test]
async fn a_refused_request_of_a_known_caller_has_one_event_in_the_run_of_the_answers() -> TestResult
{
    let rig = rig()?;
    assert_eq!(rig.ask().await?, StatusCode::OK);
    let stranger = Signer::new("k1")?.sign(&claims())?;
    let mut expected = Vec::new();
    for (number, body, status, cause) in [
        (
            2,
            "sent-body".to_owned(),
            StatusCode::BAD_REQUEST,
            "malformed_request",
        ),
        (
            3,
            "p".repeat(20_000),
            StatusCode::PAYLOAD_TOO_LARGE,
            "request_too_large",
        ),
        (
            4,
            body_of("file:x#viewer", &stranger).to_string(),
            StatusCode::BAD_REQUEST,
            "invalid_subject_token",
        ),
        (
            5,
            body_of(&format!("file:x#{}", "r".repeat(65)), &rig.token("bob")?).to_string(),
            StatusCode::BAD_REQUEST,
            "malformed_request",
        ),
    ] {
        assert_eq!(rig.send_as("billing", body).await?, status);
        expected.push(envelope(
            "sungma.check.refused_request",
            &format!("id-{}", number + 2),
            "id-1",
            number,
            refused_request(&format!("sungma-{number}"), cause),
        ));
    }
    let kept = rig.answers.kept();
    assert_eq!(kept.get(1..), Some(expected.as_slice()));
    assert_eq!(
        kept.first().map(|event| at(event, "/sequence")),
        Some(&json!(1))
    );
    assert_eq!(rig.refused.kept(), Vec::<Value>::new());
    Ok(())
}

#[tokio::test]
async fn a_subject_token_that_cannot_be_checked_has_an_event() -> TestResult {
    let rig = rig()?;
    assert_eq!(rig.ask().await?, StatusCode::OK);
    rig.keys.fail();
    rig.clock.advance(Duration::from_secs(60));
    let unheld = Signer::new("k2")?.sign(&claims())?;
    let body = body_of("file:x#viewer", &unheld).to_string();
    assert_eq!(
        rig.send_as("billing", body).await?,
        StatusCode::SERVICE_UNAVAILABLE
    );
    let kept = rig.answers.kept();
    let last = kept.last().ok_or("no event")?;
    assert_eq!(at(last, "/type"), "sungma.check.refused_request");
    assert_eq!(at(last, "/data/cause"), "unchecked_subject_token");
    assert_eq!(at(last, "/data/request/caller/identity"), &json!("billing"));
    Ok(())
}

#[tokio::test]
async fn a_refusal_that_cannot_be_recorded_is_refused_all_the_same() -> TestResult {
    let rig = rig()?;
    rig.answers.set(Mode::Fails);
    let body = body_of("file:x#viewer", "sent-token").to_string();
    for (body, status) in [
        ("sent-body".to_owned(), StatusCode::BAD_REQUEST),
        (body, StatusCode::BAD_REQUEST),
        ("p".repeat(20_000), StatusCode::PAYLOAD_TOO_LARGE),
    ] {
        assert_eq!(rig.send_as("billing", body).await?, status);
    }
    assert_eq!(rig.answers.asked(), 3);
    Ok(())
}

#[tokio::test]
async fn e41_each_bad_bearer_token_has_an_event_with_its_cause() -> TestResult {
    let rig = rig()?;
    let long = "s".repeat(256);
    let id_token = rig.signer.sign_parts(
        &with(rig.signer.header(), json!({ "typ": "JWT" }))?,
        &claims().to_string(),
    )?;
    let none = Value::Null;
    let alice = json!("alice");
    let tokens = [
        (None, "missing", &none),
        (Some("nonsense".to_owned()), "malformed", &none),
        (Some(id_token), "malformed", &alice),
        (
            Some(Signer::new("k1")?.sign(&claims())?),
            "badly_signed",
            &none,
        ),
        (
            Some(rig.sign(json!({ "iss": "https://other.test" }))?),
            "badly_signed",
            &none,
        ),
        (
            Some(rig.sign(json!({ "exp": NOW - 301 }))?),
            "expired",
            &alice,
        ),
        (
            Some(rig.sign(json!({ "nbf": NOW + 301 }))?),
            "not_yet_valid",
            &alice,
        ),
        (
            Some(rig.sign(json!({ "aud": "other" }))?),
            "for_another_service",
            &alice,
        ),
        (
            Some(rig.sign(json!({ "sub": null }))?),
            "without_sub",
            &none,
        ),
        (
            Some(rig.sign(json!({ "client_id": null }))?),
            "without_client_id",
            &alice,
        ),
        (Some(rig.sign(json!({ "sub": long }))?), "past_limit", &none),
        (
            Some(rig.sign(json!({ "client_id": long }))?),
            "past_limit",
            &alice,
        ),
    ];
    let mut expected = Vec::new();
    for (number, (token, cause, identity)) in (1..).zip(&tokens) {
        let request = from("203.0.113.7", token.as_deref())?;
        assert_eq!(rig.send(request).await?, StatusCode::UNAUTHORIZED);
        expected.push(envelope(
            "sungma.check.unauthenticated_request",
            &format!("id-{}", number + 2),
            "id-2",
            number,
            unauthenticated(
                &format!("sungma-{number}"),
                json!("203.0.113.7"),
                cause,
                (*identity).clone(),
            ),
        ));
    }
    let kept = rig.refused.kept();
    assert_eq!(kept, expected);
    assert_eq!(rig.answers.kept(), Vec::<Value>::new());
    let written = format!("{kept:?}");
    assert!(!written.contains("sent"), "{written}");
    assert!(!written.contains(&long), "{written}");
    for (token, ..) in &tokens {
        for part in token.iter().flat_map(|token| token.split('.')) {
            assert!(!written.contains(part), "{written}");
        }
    }
    Ok(())
}

#[tokio::test]
async fn e59_a_bearer_token_that_cannot_be_checked_has_an_event_that_names_nobody() -> TestResult {
    let rig = rig()?;
    rig.keys.fail();
    let token = rig.token("billing")?;
    assert_eq!(
        rig.send(post(Some(&token), "sent-body")?).await?,
        StatusCode::SERVICE_UNAVAILABLE
    );
    let kept = rig.refused.kept();
    let data = kept.first().map(|event| at(event, "/data"));
    let expected = unauthenticated("sungma-1", Value::Null, "unchecked", Value::Null);
    assert_eq!(data, Some(&expected));
    Ok(())
}

#[tokio::test(start_paused = true)]
async fn a_flood_is_refused_at_once_counted_and_holds_up_no_verdict() -> TestResult {
    let rig = rig()?;
    rig.refused.set(Mode::NeverAnswers);
    let started = Instant::now();
    let held = rig.send_at_once(ROOM).await?;
    assert_eq!(rig.refused.asked(), ROOM);
    rig.send_without_token(100).await?;
    assert_eq!(rig.ask().await?, StatusCode::OK);
    assert_eq!(started.elapsed(), Duration::ZERO);
    assert_eq!(rig.refused.asked(), ROOM);
    let answers = rig.answers.kept();
    let verdict = answers.first().ok_or("no verdict")?;
    assert_eq!(at(verdict, "/source/run"), "id-1");
    assert_eq!(at(verdict, "/sequence"), 1);
    all_refused(held).await?;
    assert_eq!(started.elapsed(), WAIT);
    let data = rig.counted().await?;
    assert_eq!(at(&data, "/unauthenticated"), &missing(ROOM + 100));
    rig.send_without_token(1).await?;
    assert_eq!(rig.refused.kept().len(), 1);
    Ok(())
}

#[tokio::test]
async fn only_so_many_have_an_event_in_one_interval_and_the_rest_are_counted() -> TestResult {
    let rig = limited_to(3)?;
    for _ in 0..2 {
        rig.send_without_token(10).await?;
        assert_eq!(rig.refused.kept().len(), 3);
        let data = rig.counted().await?;
        assert_eq!(at(&data, "/unauthenticated"), &missing(7));
    }
    Ok(())
}

#[tokio::test]
async fn an_interval_with_nothing_to_count_starts_the_limit_again() -> TestResult {
    let rig = limited_to(2)?;
    rig.send_without_token(2).await?;
    rig.clock.advance(INTERVAL);
    rig.refusals.record_counts().await;
    assert_eq!(rig.refused.take().len(), 2);
    rig.send_without_token(3).await?;
    assert_eq!(rig.refused.kept().len(), 2);
    assert_eq!(at(&rig.counted().await?, "/unauthenticated"), &missing(1));
    Ok(())
}

#[tokio::test]
async fn counts_that_cannot_be_recorded_start_the_limit_again() -> TestResult {
    let rig = limited_to(1)?;
    rig.send_without_token(3).await?;
    rig.refused.set(Mode::Fails);
    rig.clock.advance(INTERVAL);
    rig.refusals.record_counts().await;
    rig.refused.take();
    rig.refused.set(Mode::Records);
    rig.send_without_token(2).await?;
    assert_eq!(rig.refused.kept().len(), 1);
    assert_eq!(at(&rig.counted().await?, "/unauthenticated"), &missing(3));
    Ok(())
}

#[tokio::test]
async fn an_event_that_cannot_be_recorded_counts_toward_the_limit() -> TestResult {
    let rig = limited_to(2)?;
    rig.refused.set(Mode::Fails);
    rig.send_without_token(1).await?;
    rig.refused.set(Mode::Records);
    rig.send_without_token(2).await?;
    assert_eq!(rig.refused.kept().len(), 1);
    assert_eq!(at(&rig.counted().await?, "/unauthenticated"), &missing(2));
    Ok(())
}

#[tokio::test(start_paused = true)]
async fn a_request_with_no_room_does_not_count_toward_the_limit() -> TestResult {
    let rig = limited_to(u32::try_from(ROOM)? + 1)?;
    rig.refused.set(Mode::NeverAnswers);
    let held = rig.send_at_once(ROOM).await?;
    rig.send_without_token(5).await?;
    all_refused(held).await?;
    rig.refused.set(Mode::Records);
    rig.send_without_token(2).await?;
    assert_eq!(rig.refused.kept().len(), 1);
    let data = rig.counted().await?;
    assert_eq!(at(&data, "/unauthenticated"), &missing(ROOM + 6));
    Ok(())
}

#[tokio::test(start_paused = true)]
async fn requests_at_once_never_go_past_the_limit() -> TestResult {
    let rig = limited_to(5)?;
    rig.refused.set(Mode::NeverAnswers);
    let sent = rig.send_at_once(40).await?;
    assert_eq!(rig.refused.asked(), 5);
    all_refused(sent).await?;
    assert_eq!(rig.refused.asked(), 5);
    let data = rig.counted().await?;
    assert_eq!(at(&data, "/unauthenticated"), &missing(40));
    Ok(())
}

#[tokio::test]
async fn only_so_many_addresses_are_counted_by_name() -> TestResult {
    let rig = Made {
        addresses: 2,
        ..made()?
    }
    .rig()?;
    rig.refused.set(Mode::Fails);
    for address in [
        "203.0.113.1",
        "203.0.113.2",
        "203.0.113.3",
        "203.0.113.4",
        "203.0.113.1",
        "nowhere",
    ] {
        assert_eq!(
            rig.send(from(address, None)?).await?,
            StatusCode::UNAUTHORIZED
        );
    }
    let expired = rig.sign(json!({ "exp": NOW - 301 }))?;
    for address in ["203.0.113.2", "203.0.113.5"] {
        rig.send(from(address, Some(&expired))?).await?;
    }
    let data = rig.counted().await?;
    let expected = json!([
        { "cause": "missing", "address": "203.0.113.1", "count": 2 },
        { "cause": "expired", "address": "203.0.113.2", "count": 1 },
        { "cause": "missing", "address": "203.0.113.2", "count": 1 },
        { "cause": "expired", "address": null, "count": 1 },
        { "cause": "missing", "address": null, "count": 3 },
    ]);
    assert_eq!(at(&data, "/unauthenticated"), &expected);
    Ok(())
}

#[tokio::test]
async fn e55_a_caller_over_its_limit_is_counted_by_client_id() -> TestResult {
    let rig = Made {
        rate: 100,
        ..made()?
    }
    .rig()?;
    let billing = rig.token("billing")?;
    let mut refused = 0;
    for _ in 0..150 {
        let status = rig.send(post(Some(&billing), "sent-body")?).await?;
        refused += u32::from(status == StatusCode::TOO_MANY_REQUESTS);
    }
    assert_eq!(refused, 50);
    assert_eq!(
        rig.send_as("mallory", "sent-body").await?,
        StatusCode::BAD_REQUEST
    );
    assert_eq!(rig.answers.kept().len(), 101);
    assert_eq!(rig.refused.kept(), Vec::<Value>::new());
    rig.clock.advance(INTERVAL);
    rig.refusals.record_counts().await;
    let data = json!({
        "from": STARTED,
        "to": "2027-01-15T08:01:00Z",
        "rate_limited": [{ "client_id": "billing-client", "count": 50 }],
        "unauthenticated": [],
    });
    let expected = with(
        envelope("sungma.check.refused_counts", "id-104", "id-2", 1, data),
        json!({ "time": "2027-01-15T08:01:00Z" }),
    )?;
    assert_eq!(rig.refused.kept(), [expected]);
    Ok(())
}

#[tokio::test]
async fn counts_are_told_once_and_none_when_there_is_nothing_to_tell() -> TestResult {
    let rig = rig()?;
    assert_eq!(rig.counted().await?, Value::Null);
    rig.clock.advance(INTERVAL);
    assert_eq!(rig.counted().await?, Value::Null);
    rig.refused.set(Mode::Fails);
    rig.send(from("203.0.113.7", None)?).await?;
    rig.clock.advance(INTERVAL);
    let data = rig.counted().await?;
    assert_eq!(at(&data, "/from"), "2027-01-15T08:01:00Z");
    assert_eq!(at(&data, "/to"), "2027-01-15T08:02:00Z");
    assert_eq!(at(&data, "/unauthenticated/0/count"), 1);
    assert_eq!(rig.counted().await?, Value::Null);
    Ok(())
}

#[tokio::test(start_paused = true)]
async fn counts_that_cannot_be_recorded_are_told_next_time() -> TestResult {
    let rig = Made {
        addresses: 1,
        rate: 1,
        ..made()?
    }
    .rig()?;
    let billing = rig.token("billing")?;
    let limited = || post(Some(&billing), "sent-body");
    rig.send(limited()?).await?;
    rig.send(limited()?).await?;
    rig.refused.set(Mode::Fails);
    rig.send(from("203.0.113.1", None)?).await?;
    rig.send(from("nowhere", None)?).await?;
    rig.clock.advance(INTERVAL);
    rig.refused.set(Mode::NeverAnswers);
    let asked = rig.refused.asked();
    let refusals = Arc::clone(&rig.refusals);
    let recording = tokio::spawn(async move { refusals.record_counts().await });
    settle().await;
    assert_eq!(rig.refused.asked(), asked + 1);
    rig.refused.set(Mode::Fails);
    rig.send(limited()?).await?;
    rig.send(limited()?).await?;
    rig.send(from("203.0.113.2", None)?).await?;
    recording.await?;
    rig.clock.advance(INTERVAL);
    let data = rig.counted().await?;
    let expected = json!({
        "from": STARTED,
        "to": "2027-01-15T08:02:00Z",
        "rate_limited": [{ "client_id": "billing-client", "count": 2 }],
        "unauthenticated": [
            { "cause": "missing", "address": "203.0.113.1", "count": 1 },
            { "cause": "missing", "address": null, "count": 2 },
        ],
    });
    assert_eq!(data, expected);
    Ok(())
}

#[tokio::test(start_paused = true)]
async fn counts_whose_recording_is_dropped_are_told_next_time() -> TestResult {
    let rig = rig()?;
    rig.refused.set(Mode::Fails);
    rig.send(from("203.0.113.1", None)?).await?;
    rig.refused.set(Mode::NeverAnswers);
    let refusals = Arc::clone(&rig.refusals);
    let recording = tokio::spawn(async move { refusals.record_counts().await });
    settle().await;
    recording.abort();
    assert!(recording.await.is_err());
    let data = rig.counted().await?;
    assert_eq!(at(&data, "/unauthenticated/0/count"), 1);
    Ok(())
}

#[tokio::test(start_paused = true)]
async fn a_last_count_waits_for_the_one_in_flight() -> TestResult {
    let rig = rig()?;
    rig.refused.set(Mode::Fails);
    rig.send(from("203.0.113.1", None)?).await?;
    rig.refused.set(Mode::NeverAnswers);
    let refusals = Arc::clone(&rig.refusals);
    let in_flight = tokio::spawn(async move { refusals.record_counts().await });
    settle().await;
    rig.refused.set(Mode::Records);
    rig.refusals.record_counts().await;
    in_flight.await?;
    let kept = rig.refused.kept();
    let count = kept
        .first()
        .map(|event| at(event, "/data/unauthenticated/0/count"));
    assert_eq!(count, Some(&json!(1)));
    Ok(())
}

#[tokio::test(start_paused = true)]
async fn a_store_that_panics_does_not_end_the_counting() -> TestResult {
    let rig = rig()?;
    rig.refused.set(Mode::Fails);
    rig.send(from("203.0.113.1", None)?).await?;
    rig.refused.set(Mode::Panics);
    let refusals = Arc::clone(&rig.refusals);
    let counting = tokio::spawn(async move { refusals.keep_counting().await });
    sleep(INTERVAL + Duration::from_millis(1)).await;
    assert!(!counting.is_finished());
    rig.refused.set(Mode::Records);
    sleep(INTERVAL).await;
    let kept = rig.refused.kept();
    let count = kept
        .first()
        .map(|event| at(event, "/data/unauthenticated/0/count"));
    assert_eq!(count, Some(&json!(1)));
    counting.abort();
    Ok(())
}

#[tokio::test(start_paused = true)]
async fn counts_are_recorded_at_each_interval() -> TestResult {
    let rig = rig()?;
    rig.refused.set(Mode::Fails);
    rig.send(from("203.0.113.1", None)?).await?;
    rig.refused.set(Mode::Records);
    let refusals = Arc::clone(&rig.refusals);
    let counting = tokio::spawn(async move { refusals.keep_counting().await });
    sleep(INTERVAL - Duration::from_millis(1)).await;
    assert_eq!(rig.refused.kept(), Vec::<Value>::new());
    sleep(Duration::from_millis(2)).await;
    assert_eq!(rig.refused.kept().len(), 1);
    sleep(INTERVAL).await;
    assert_eq!(rig.refused.kept().len(), 1);
    rig.refused.set(Mode::Fails);
    rig.send(from("203.0.113.1", None)?).await?;
    rig.refused.set(Mode::Records);
    sleep(INTERVAL).await;
    assert_eq!(rig.refused.kept().len(), 2);
    counting.abort();
    Ok(())
}

#[tokio::test]
async fn the_address_is_the_one_the_edge_saw() -> TestResult {
    let rig = rig()?;
    let value = |text: &str| HeaderValue::from_str(text);
    let cases = [
        (vec![value("203.0.113.7")?], json!("203.0.113.7")),
        (vec![value("10.0.0.1, 203.0.113.7")?], json!("203.0.113.7")),
        (
            vec![value("10.0.0.1")?, value("10.0.0.2,  203.0.113.7 ")?],
            json!("203.0.113.7"),
        ),
        (
            vec![HeaderValue::from_bytes(b"\xff, 203.0.113.7")?],
            json!("203.0.113.7"),
        ),
        (vec![value("203.0.113.7:4711")?], json!("203.0.113.7")),
        (vec![value("2001:db8::7")?], json!("2001:db8::7")),
        (vec![value("[2001:db8::7]:4711")?], json!("2001:db8::7")),
        (vec![value("203.0.113.7, sent-text")?], Value::Null),
        (vec![value("203.0.113.7,")?], Value::Null),
        (vec![value("203.0.113.7")?, value("unknown")?], Value::Null),
        (vec![HeaderValue::from_bytes(b"\xff")?], Value::Null),
        (Vec::new(), Value::Null),
    ];
    for (values, expected) in cases {
        let mut request = post(None, "sent-body")?;
        request
            .extensions_mut()
            .insert(ConnectInfo(PEER.parse::<SocketAddr>()?));
        for value in &values {
            request.headers_mut().append(ADDRESS, value.clone());
        }
        rig.send(request).await?;
        let events = rig.refused.take();
        let event = events.first().ok_or("no event")?;
        assert_eq!(at(event, "/data/request/address"), &expected, "{values:?}");
        assert!(!event.to_string().contains("sent"));
    }
    Ok(())
}

#[tokio::test]
async fn with_no_address_header_the_address_is_the_peers() -> TestResult {
    let rig = Made {
        header: None,
        ..made()?
    }
    .rig()?;
    for (peer, expected) in [(Some(PEER), json!("192.0.2.1")), (None, Value::Null)] {
        let mut request = from("203.0.113.7", None)?;
        if let Some(peer) = peer {
            request
                .extensions_mut()
                .insert(ConnectInfo(peer.parse::<SocketAddr>()?));
        }
        rig.send(request).await?;
        let events = rig.refused.take();
        let event = events.first().ok_or("no event")?;
        assert_eq!(at(event, "/data/request/address"), &expected);
    }
    let listener = TcpListener::bind("127.0.0.1:0").await?;
    let address = listener.local_addr()?;
    let app = rig
        .router
        .clone()
        .into_make_service_with_connect_info::<SocketAddr>();
    let server = tokio::spawn(async move { axum::serve(listener, app).await });
    let mut stream = TcpStream::connect(address).await?;
    let request =
        "POST /check HTTP/1.1\r\nhost: a\r\ncontent-length: 0\r\nconnection: close\r\n\r\n";
    stream.write_all(request.as_bytes()).await?;
    let mut answered = String::new();
    stream.read_to_string(&mut answered).await?;
    server.abort();
    let events = rig.refused.take();
    let event = events.first().ok_or("no event")?;
    assert_eq!(at(event, "/data/request/address"), "127.0.0.1");
    Ok(())
}

#[tokio::test]
async fn a_bad_bearer_token_is_recorded_when_the_caller_goes_away() -> TestResult {
    let rig = rig()?;
    rig.keys.stick();
    let token = rig.token("billing")?;
    let sending = tokio::spawn(send(rig.router.clone(), post(Some(&token), "sent-body")?));
    settle().await;
    sending.abort();
    assert!(sending.await.is_err());
    rig.keys.fail();
    rig.keys.release();
    settle().await;
    assert_eq!(rig.refused.kept().len(), 1);
    Ok(())
}

#[tokio::test]
async fn a_refused_request_is_recorded_when_the_caller_goes_away() -> TestResult {
    let rig = rig()?;
    let (open, opened) = tokio::sync::oneshot::channel::<()>();
    let body = Body::from_stream(stream::once(async move {
        drop(opened.await);
        Ok::<_, Infallible>(Bytes::from_static(b"sent-body"))
    }));
    let token = rig.token("billing")?;
    let sending = tokio::spawn(send(rig.router.clone(), post(Some(&token), body)?));
    settle().await;
    sending.abort();
    assert!(sending.await.is_err());
    assert_eq!(rig.answers.kept(), Vec::<Value>::new());
    assert!(open.send(()).is_ok());
    settle().await;
    let kept = rig.answers.kept();
    let cause = kept.first().map(|event| at(event, "/data/cause"));
    assert_eq!(cause, Some(&json!("malformed_request")));
    Ok(())
}

fn examples(spec: &str) -> TestResult<Vec<Value>> {
    spec.split("```json\n")
        .skip(1)
        .map(|block| {
            let (json, _) = block.split_once("\n```").ok_or("an open block")?;
            Ok(serde_json::from_str(json)?)
        })
        .collect()
}

#[tokio::test]
async fn the_examples_of_the_events_specification_are_what_the_code_writes() -> TestResult {
    let rig = Made { rate: 2, ..made()? }.rig()?;
    let body = body_of("file:x#viewer", &rig.token("bob")?).to_string();
    let billing = rig.token("billing")?;
    let asked = || post(Some(&billing), body.clone());
    let expired = rig.sign(json!({ "sub": "mallory", "exp": NOW - 301 }))?;
    rig.clock.advance(Duration::from_millis(250));
    assert_eq!(rig.send(asked()?).await?, StatusCode::OK);
    assert_eq!(
        rig.send(post(Some(&billing), "{")?).await?,
        StatusCode::BAD_REQUEST
    );
    let request = from("203.0.113.7", Some(&expired))?;
    assert_eq!(rig.send(request).await?, StatusCode::UNAUTHORIZED);
    let mut written = rig.answers.kept();
    written.extend(rig.refused.take());
    assert_eq!(rig.send(asked()?).await?, StatusCode::TOO_MANY_REQUESTS);
    rig.refused.set(Mode::Fails);
    rig.send(from("203.0.113.7", None)?).await?;
    rig.send(from("unknown", None)?).await?;
    rig.clock.advance(INTERVAL);
    rig.refused.take();
    rig.refused.set(Mode::Records);
    rig.refusals.record_counts().await;
    written.extend(rig.refused.take());
    let spec = include_str!("../../docs/specs/events.md").replace("\r\n", "\n");
    let mut expected = examples(&spec)?;
    for event in expected.iter_mut().chain(&mut written) {
        if let Some(version) = event.pointer_mut("/source/version") {
            assert!(version.is_string());
            *version = json!("");
        }
    }
    assert_eq!(expected, written, "{written:#?}");
    Ok(())
}
