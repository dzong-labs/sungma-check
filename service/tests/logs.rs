mod common;
mod issuer;

use std::{
    collections::BTreeMap,
    convert::Infallible,
    fmt::Debug,
    num::NonZeroU32,
    sync::{Arc, Mutex},
    time::Duration,
};

use axum::{
    Router,
    body::{Body, Bytes, to_bytes},
    http::{Request, StatusCode, header},
};
use common::{
    Captured, Dependency, FakeEvents, Fixed, Mode, Numbered, Panics, State, World, about_bob,
    checkers, fact, files, held, identity, recorder, refusals_over, request, set,
};
use futures_util::stream;
use issuer::{
    AUDIENCE, FakeKeys, ISSUER, ManualClock, Signer, TestResult, claims, settle, spawn_many, with,
};
use serde_json::{Value, json};
use sungma_check::{
    ReadError,
    testkit::{down, garbled},
};
use sungma_check_service::{
    Answer, Refusals, RefusedRequest, RequestRecord,
    eventing::{Event, EventStore, Unrecorded},
    http::{Limiter, Sources, health_router, router},
    settings::{LogFormat, RateLimit, Settings},
    tokens,
};
use tokio::sync::watch;
use tower::ServiceExt;
use tracing::{
    Level, Metadata, Subscriber,
    field::{Field, Visit},
    span,
    subscriber::{DefaultGuard, set_default},
};

type Validator = tokens::Validator<FakeKeys, ManualClock>;
type Fields = BTreeMap<String, String>;

const HOUR: Duration = Duration::from_secs(3600);
const WAIT: Duration = Duration::from_secs(3);
const NEW_TRACE: &str = "00000000000000000000000000000007";
const GIVEN_TRACE: &str = "4bf92f3577b34da6a3ce929d0e0e4736";
const NAMESPACE: &str = "sentnamespace";
const RELATION: &str = "sentrelation";
const RESOURCE: &str = "sent-resource";

#[derive(Clone, PartialEq, Eq, Debug)]
struct Entry {
    level: Level,
    fields: Fields,
}

#[derive(Clone, Default)]
struct Logs(Arc<Mutex<Vec<Entry>>>);

struct Written<'a>(&'a mut Fields);

impl Visit for Written<'_> {
    fn record_str(&mut self, field: &Field, value: &str) {
        self.0.insert(field.name().into(), value.into());
    }

    fn record_debug(&mut self, field: &Field, value: &dyn Debug) {
        self.0.insert(field.name().into(), format!("{value:?}"));
    }
}

impl Logs {
    fn capture() -> (Self, DefaultGuard) {
        let logs = Self::default();
        let guard = set_default(logs.clone());
        (logs, guard)
    }

    fn keep(&self, metadata: &Metadata<'_>, record: impl FnOnce(&mut Written<'_>)) {
        let mut fields = Fields::new();
        record(&mut Written(&mut fields));
        held(&self.0).push(Entry {
            level: *metadata.level(),
            fields,
        });
    }

    fn take(&self) -> Vec<Entry> {
        std::mem::take(&mut *held(&self.0))
    }
}

impl Subscriber for Logs {
    fn enabled(&self, _: &Metadata<'_>) -> bool {
        true
    }

    fn new_span(&self, attributes: &span::Attributes<'_>) -> span::Id {
        self.keep(attributes.metadata(), |written| attributes.record(written));
        span::Id::from_u64(1)
    }

    fn record(&self, _: &span::Id, values: &span::Record<'_>) {
        let mut fields = Fields::new();
        values.record(&mut Written(&mut fields));
        held(&self.0).push(Entry {
            level: Level::TRACE,
            fields,
        });
    }

    fn record_follows_from(&self, _: &span::Id, _: &span::Id) {}

    fn event(&self, event: &tracing::Event<'_>) {
        self.keep(event.metadata(), |written| event.record(written));
    }

    fn enter(&self, _: &span::Id) {}

    fn exit(&self, _: &span::Id) {}
}

fn entry(level: Level, fields: &[(&str, &str)]) -> Entry {
    Entry {
        level,
        fields: fields
            .iter()
            .map(|(name, value)| ((*name).into(), (*value).into()))
            .collect(),
    }
}

fn request_failed(id: &str, trace_id: &str, failed: &str, error: &str) -> Entry {
    entry(
        Level::ERROR,
        &[
            ("message", "a request failed"),
            ("request_id", id),
            ("trace_id", trace_id),
            ("failed", failed),
            ("error", error),
        ],
    )
}

fn panicked(id: &str, trace_id: &str) -> Entry {
    entry(
        Level::ERROR,
        &[
            ("message", "a request failed"),
            ("request_id", id),
            ("trace_id", trace_id),
            ("failed", "panic"),
        ],
    )
}

fn fetch_failed(error: &str) -> Entry {
    entry(
        Level::WARN,
        &[
            ("message", "a fetch of the signing keys failed"),
            ("error", error),
        ],
    )
}

fn unreached(dependency: &str, error: &str) -> Entry {
    entry(
        Level::WARN,
        &[
            ("message", "a dependency is not reached"),
            ("dependency", dependency),
            ("error", error),
        ],
    )
}

struct Rig {
    router: Router,
    keys: FakeKeys,
    clock: ManualClock,
    signer: Signer,
    sent: Mutex<Vec<String>>,
    refused: Captured,
    refusals: Arc<Refusals<Captured, ManualClock, Numbered, Fixed>>,
}

fn world() -> Result<World, ReadError> {
    let checker = format!("{NAMESPACE}/{RELATION}@1");
    let may_ask = fact(checkers(&checker), identity("sent-caller"));
    let member = fact(set(NAMESPACE, RESOURCE, RELATION), identity("sent-subject"));
    Ok(World::new(10)?
        .declare(1, NAMESPACE, RELATION)?
        .resources(&[RESOURCE])
        .identities(&["sent-caller", "sent-subject", "sent-stranger"])
        .write(2, may_ask.set, may_ask.subject)
        .write(3, member.set, member.subject))
}

fn rig_of<E>(world: World, events: E, limit: u32) -> TestResult<Rig>
where
    E: EventStore<RequestRecord> + EventStore<RefusedRequest> + Send + Sync + 'static,
{
    let (validator, keys, clock, signer) = validator()?;
    let service = world.serve_with(Arc::new(recorder(events)));
    let sources = Sources {
        clock: clock.clone(),
        ids: Numbered::default(),
        trace_ids: Fixed,
    };
    let (refused_events, refusals) = refusals_over(
        clock.clone(),
        clock.clone(),
        Numbered::default(),
        1000,
        1000,
    );
    let limit = RateLimit {
        requests_per_second: NonZeroU32::new(limit).ok_or("a rate of zero")?,
        clients: [].into(),
    };
    let router = router(
        Arc::new(service),
        validator,
        Arc::new(Limiter::new(limit, clock.clone())),
        Arc::clone(&refusals),
        None,
        Duration::from_secs(10),
        sources,
    );
    Ok(Rig {
        router,
        keys,
        clock,
        signer,
        sent: Mutex::default(),
        refused: refused_events,
        refusals,
    })
}

fn body_of(subject_token: &str) -> Value {
    let set = format!("{NAMESPACE}:{RESOURCE}#{RELATION}");
    json!({ "set": set, "subject_token": subject_token })
}

impl Rig {
    fn token_of(&self, signer: &Signer, sub: &str) -> TestResult<String> {
        let claims = with(claims(), json!({ "sub": sub, "client_id": "sent-client" }))?;
        let token = signer.sign(&claims)?;
        let mut sent = held(&self.sent);
        sent.extend(token.split('.').map(str::to_owned));
        Ok(token)
    }

    fn token(&self, sub: &str) -> TestResult<String> {
        self.token_of(&self.signer, sub)
    }

    async fn post(
        &self,
        bearer: &str,
        body: &str,
        traceparent: Option<&str>,
    ) -> TestResult<StatusCode> {
        let mut request = Request::post("/check")
            .header(header::CONTENT_TYPE, "application/json")
            .header(header::AUTHORIZATION, format!("Bearer {bearer}"));
        if let Some(trace_id) = traceparent {
            let value = format!("00-{trace_id}-00f067aa0ba902b7-01");
            request = request.header("traceparent", value);
        }
        let request = request.body(Body::from(body.to_owned()))?;
        Ok(self.router.clone().oneshot(request).await?.status())
    }

    async fn ask(&self, traceparent: Option<&str>) -> TestResult<StatusCode> {
        let body = body_of(&self.token("sent-subject")?).to_string();
        self.post(&self.token("sent-caller")?, &body, traceparent)
            .await
    }

    fn assert_names_nothing(&self, entries: &[Entry]) {
        let shown = format!("{entries:?}");
        assert!(!shown.contains("sent"), "{shown}");
        for (number, part) in held(&self.sent).iter().enumerate() {
            assert!(!shown.contains(part.as_str()), "part {number} of a token");
        }
    }
}

#[tokio::test]
async fn each_failure_of_a_request_is_one_entry_with_its_ids() -> TestResult {
    let (logs, _guard) = Logs::capture();
    let of_filter = checkers(&format!("{NAMESPACE}/{RELATION}@1"));
    let of_question = set(NAMESPACE, RESOURCE, RELATION);
    let failed = |failed, error| request_failed("id-1", NEW_TRACE, failed, error);
    let read = "no verdict: a read failed";
    let bad = "no verdict: a read gave bad data";
    for (world, mode, status, expected) in [
        (
            world()?.fail_facts(of_filter, down()),
            Mode::Records,
            StatusCode::SERVICE_UNAVAILABLE,
            vec![failed("filter_check", read)],
        ),
        (
            world()?.fail_facts(of_question, garbled()),
            Mode::Records,
            StatusCode::INTERNAL_SERVER_ERROR,
            vec![failed("question_check", bad)],
        ),
        (
            world()?,
            Mode::Fails,
            StatusCode::SERVICE_UNAVAILABLE,
            vec![failed("event", "down")],
        ),
        (
            world()?.fail_facts(of_question, down()),
            Mode::Fails,
            StatusCode::SERVICE_UNAVAILABLE,
            vec![failed("question_check", read), failed("event", "down")],
        ),
        (
            world()?.fail_facts(of_filter, garbled()),
            Mode::Fails,
            StatusCode::SERVICE_UNAVAILABLE,
            vec![failed("filter_check", bad), failed("event", "down")],
        ),
    ] {
        let rig = rig_of(world, FakeEvents::new(mode), 10)?;
        assert_eq!(rig.ask(None).await?, status);
        let entries = logs.take();
        assert_eq!(entries, expected);
        rig.assert_names_nothing(&entries);
    }
    Ok(())
}

#[tokio::test]
async fn only_a_subject_token_that_cannot_be_checked_has_an_entry_of_its_own() -> TestResult {
    let (logs, _guard) = Logs::capture();
    let rig = rig_of(world()?, FakeEvents::default(), 10)?;
    assert_eq!(rig.ask(None).await?, StatusCode::OK);
    assert_eq!(logs.take(), []);
    rig.keys.fail();
    rig.clock.advance(Duration::from_secs(60));
    let unheld = rig.token_of(&Signer::new("k2")?, "sent-stranger")?;
    let error = "the issuer could not be reached";
    let body = body_of(&unheld).to_string();
    let caller = rig.token("sent-caller")?;
    let mut entries = Vec::new();
    for (bearer, traceparent) in [
        (&unheld, Some(GIVEN_TRACE)),
        (&caller, Some(GIVEN_TRACE)),
        (&caller, None),
    ] {
        let status = rig.post(bearer, &body, traceparent).await?;
        assert_eq!(status, StatusCode::SERVICE_UNAVAILABLE);
        entries.append(&mut logs.take());
    }
    let expected = [
        fetch_failed(error),
        request_failed("id-3", GIVEN_TRACE, "subject_token", error),
        request_failed("id-4", NEW_TRACE, "subject_token", error),
    ];
    assert_eq!(entries, expected);
    rig.assert_names_nothing(&entries);
    Ok(())
}

#[tokio::test]
async fn a_panic_is_logged_without_its_text() -> TestResult {
    let (logs, _guard) = Logs::capture();
    let rig = rig_of(world()?, Panics, 10)?;
    let status = rig.ask(Some(GIVEN_TRACE)).await?;
    assert_eq!(status, StatusCode::INTERNAL_SERVER_ERROR);
    let entries = logs.take();
    assert_eq!(entries, [panicked("id-1", GIVEN_TRACE)]);
    rig.assert_names_nothing(&entries);
    Ok(())
}

#[tokio::test]
async fn a_panic_while_recording_a_refusal_is_logged_and_the_request_is_refused() -> TestResult {
    let (logs, _guard) = Logs::capture();
    let rig = rig_of(world()?, Panics, 10)?;
    let caller = rig.token("sent-caller")?;
    let status = rig.post(&caller, "sent-body", Some(GIVEN_TRACE)).await?;
    assert_eq!(status, StatusCode::BAD_REQUEST);
    let entries = logs.take();
    assert_eq!(entries, [panicked("id-1", GIVEN_TRACE)]);
    rig.assert_names_nothing(&entries);
    Ok(())
}

#[tokio::test]
async fn a_panic_outside_the_answering_is_logged_with_the_id_of_the_reply() -> TestResult {
    let (logs, _guard) = Logs::capture();
    let rig = rig_of(world()?, FakeEvents::default(), 10)?;
    let body = Body::from_stream(stream::once(async {
        assert!(logs_nothing(), "sent-body");
        Ok::<_, Infallible>(Bytes::new())
    }));
    let request = Request::post("/check")
        .header(
            header::AUTHORIZATION,
            format!("Bearer {}", rig.token("sent-caller")?),
        )
        .header(
            "traceparent",
            format!("00-{GIVEN_TRACE}-00f067aa0ba902b7-01"),
        )
        .body(body)?;
    let response = rig.router.clone().oneshot(request).await?;
    assert_eq!(response.status(), StatusCode::INTERNAL_SERVER_ERROR);
    let bytes = to_bytes(response.into_body(), usize::MAX).await?;
    let reply: Value = serde_json::from_slice(&bytes)?;
    assert_eq!(reply.get("request_id"), Some(&json!("id-2")));
    let entries = logs.take();
    assert_eq!(entries, [panicked("id-2", GIVEN_TRACE)]);
    rig.assert_names_nothing(&entries);
    Ok(())
}

fn logs_nothing() -> bool {
    false
}

#[tokio::test]
async fn what_is_not_a_failure_of_the_service_is_not_logged() -> TestResult {
    let (logs, _guard) = Logs::capture();
    let rig = rig_of(world()?, FakeEvents::default(), 1)?;
    let caller = rig.token("sent-caller")?;
    let stranger = rig.token("sent-stranger")?;
    let subject = rig.token("sent-subject")?;
    let forged = rig.token_of(&Signer::new("k1")?, "sent-caller")?;
    let body = body_of(&subject);
    let ahead = with(body.clone(), json!({ "revision": "11" }))?.to_string();
    let body = body.to_string();
    for (bearer, body, status) in [
        (&forged, body.clone(), StatusCode::UNAUTHORIZED),
        (&caller, "sent-body".into(), StatusCode::BAD_REQUEST),
        (&caller, body.clone(), StatusCode::TOO_MANY_REQUESTS),
    ] {
        assert_eq!(rig.post(bearer, &body, None).await?, status);
    }
    for (bearer, body, status) in [
        (&caller, body_of("sent-token").to_string(), 400),
        (&stranger, body.clone(), 403),
        (&caller, ahead, 503),
        (&caller, body, 200),
    ] {
        rig.clock.advance(Duration::from_secs(1));
        let got = rig.post(bearer, &body, None).await?;
        assert_eq!(got.as_u16(), status);
    }
    assert_eq!(logs.take(), []);
    Ok(())
}

#[tokio::test]
async fn an_unrecorded_event_of_a_bad_token_has_one_entry_in_each_interval() -> TestResult {
    let (logs, _guard) = Logs::capture();
    let rig = rig_of(world()?, FakeEvents::default(), 10)?;
    rig.refused.set(Mode::Fails);
    let minute = Duration::from_secs(60);
    let failed = |id| request_failed(id, NEW_TRACE, "event", "down");
    let sent = || async {
        for _ in 0..3 {
            rig.post("sent-nonsense", "sent-body", None).await?;
        }
        TestResult::Ok(logs.take())
    };
    assert_eq!(sent().await?, [failed("id-1")]);
    rig.clock.advance(minute - Duration::from_secs(1));
    assert_eq!(sent().await?, []);
    rig.clock.advance(Duration::from_secs(1));
    assert_eq!(sent().await?, [failed("id-7")]);
    rig.clock.step_back(Duration::from_secs(1));
    assert_eq!(sent().await?, [failed("id-10")]);
    rig.refusals.record_counts().await;
    let uncounted = entry(
        Level::ERROR,
        &[
            (
                "message",
                "the counts of refused requests were not recorded",
            ),
            ("trace_id", NEW_TRACE),
            ("error", "down"),
        ],
    );
    assert_eq!(logs.take(), std::slice::from_ref(&uncounted));
    rig.assert_names_nothing(&[uncounted]);
    Ok(())
}

fn validator() -> TestResult<(Arc<Validator>, FakeKeys, ManualClock, Signer)> {
    let signer = Signer::new("k1")?;
    let keys = FakeKeys::new(&[&signer]);
    let clock = ManualClock::default();
    let settings = tokens::Settings::new(ISSUER.into(), AUDIENCE.into());
    let validator = Arc::new(Validator::new(settings, keys.clone(), clock.clone()));
    Ok((validator, keys, clock, signer))
}

#[tokio::test]
async fn a_failed_fetch_is_one_entry_and_so_is_the_first_that_works_again() -> TestResult {
    let (logs, _guard) = Logs::capture();
    let (validator, keys, clock, signer) = validator()?;
    keys.fail();
    keys.stick();
    let token = signer.sign(&claims())?;
    let asked = spawn_many(&validator, &token);
    settle().await;
    keys.release();
    assert!(asked.join_all().await.iter().all(Result::is_err));
    let unreachable = fetch_failed("the issuer could not be reached");
    assert_eq!(logs.take(), std::slice::from_ref(&unreachable));
    clock.advance(Duration::from_secs(10));
    assert!(validator.refresh_due().await.is_err());
    assert_eq!(logs.take(), [unreachable]);
    keys.serve(vec![signer.jwk()]);
    clock.advance(Duration::from_secs(10));
    validator.refresh_due().await?;
    let again = entry(
        Level::INFO,
        &[("message", "a fetch of the signing keys works again")],
    );
    assert_eq!(logs.take(), [again]);
    clock.advance(HOUR);
    validator.refresh_due().await?;
    assert_eq!(logs.take(), []);
    keys.break_down(true);
    clock.advance(HOUR);
    assert!(validator.refresh_due().await.is_err());
    let unfinished = fetch_failed("the fetch of the keys did not finish");
    assert_eq!(logs.take(), [unfinished]);
    Ok(())
}

async fn ready(router: &Router) -> TestResult<StatusCode> {
    let request = Request::get("/health/readiness").body(Body::empty())?;
    Ok(router.clone().oneshot(request).await?.status())
}

#[tokio::test(start_paused = true)]
async fn readiness_logs_each_dependency_it_does_not_reach_and_why() -> TestResult {
    let (logs, _guard) = Logs::capture();
    let (validator, keys, clock, _) = validator()?;
    let store = Dependency::default();
    let events = Dependency::default();
    let router = health_router(
        store.clone(),
        Arc::clone(&validator),
        Arc::new(recorder(events.clone())),
        WAIT,
    );
    ready(&router).await?;
    let no_keys = unreached("identity_provider", "no signing keys young enough");
    assert_eq!(logs.take(), std::slice::from_ref(&no_keys));
    validator.refresh_due().await?;
    assert_eq!(ready(&router).await?, StatusCode::OK);
    assert_eq!(logs.take(), []);
    let silent = "it did not answer in time";
    let secret = || ReadError::Failed("sent-secret".into());
    for (of_store, of_events, expected) in [
        (
            State::Fails(secret()),
            State::Up,
            vec![unreached("store", "a read failed")],
        ),
        (
            State::Fails(garbled()),
            State::Fails(down()),
            vec![
                unreached("store", "a read gave bad data"),
                unreached("event_store", "down"),
            ],
        ),
        (
            State::Silent,
            State::Silent,
            vec![unreached("store", silent), unreached("event_store", silent)],
        ),
    ] {
        store.set(of_store);
        events.set(of_events);
        ready(&router).await?;
        assert_eq!(logs.take(), expected);
    }
    store.set(State::Up);
    events.set(State::Up);
    keys.fail();
    clock.advance(HOUR * 3 / 4);
    assert!(validator.refresh_due().await.is_err());
    logs.take();
    let issuer = unreached("identity_provider", "the issuer could not be reached");
    assert_eq!(ready(&router).await?, StatusCode::OK);
    assert_eq!(logs.take(), std::slice::from_ref(&issuer));
    clock.advance(HOUR);
    ready(&router).await?;
    assert_eq!(logs.take(), [issuer]);
    Ok(())
}

fn started(settings: &Settings) -> Vec<Entry> {
    let (logs, _guard) = Logs::capture();
    settings.log_at_start();
    logs.take()
}

fn start(issuer: &str, audience: &str, jwks_url: &str, clients: &str) -> Entry {
    entry(
        Level::INFO,
        &[
            ("message", "the service started"),
            ("version", env!("CARGO_PKG_VERSION")),
            ("issuer", issuer),
            ("audience", audience),
            ("jwks_url", jwks_url),
            ("algorithms", "[ES256]"),
            ("clock_skew", "300s"),
            ("jwks_max_age", "3600s"),
            ("jwks_refetch", "30s"),
            ("jwks_retry", "10s"),
            ("jwks_timeout", "10s"),
            ("event_wait", "1s"),
            ("health_wait", "1s"),
            ("rate_limit.requests_per_second", "100"),
            ("rate_limit.clients", clients),
            ("refused.count_interval", "60s"),
            ("refused.addresses", "1000"),
            ("refused.events", "1000"),
            ("address_header", "none"),
            ("listen", "127.0.0.1:8080"),
            ("health_listen", "127.0.0.1:8080"),
            ("events_file", "events.jsonl"),
            ("refused.events_file", "refused.jsonl"),
            ("log_format", "json"),
            ("depth_limit", "100"),
            ("request_wait", "10s"),
            ("stop_wait", "30s"),
        ],
    )
}

#[test]
fn the_start_gives_the_version_and_the_settings_without_secrets() -> TestResult {
    let issuer = "https://IDP.example.com:443/tenant/";
    let audience = "https://check.example.com";
    let text = format!(
        r#"
issuer = "{issuer}"
audience = "{audience}"
events_file = "events.jsonl"
refused.events_file = "refused.jsonl"
jwks_url = "https://sent-user:sent-password@idp.example.com/keys?sent=1#sent"

[rate_limit]
requests_per_second = 100

[rate_limit.clients]
sent-one = 500
sent-two = 5
"#
    );
    let mut settings = Settings::from_toml(&text)?;
    let keys = "https://idp.example.com/keys";
    assert_eq!(started(&settings), [start(issuer, audience, keys, "2")]);
    settings.rate_limit.clients.clear();
    settings.tokens.jwks_url = None;
    let expected = start(issuer, audience, "from discovery", "0");
    assert_eq!(started(&settings), std::slice::from_ref(&expected));
    settings.address_header = Some(header::FORWARDED);
    let mut expected = expected;
    expected
        .fields
        .insert("address_header".into(), "forwarded".into());
    assert_eq!(started(&settings), std::slice::from_ref(&expected));
    settings.health_listen = Some("127.0.0.1:9".parse()?);
    settings.log_format = LogFormat::Text;
    for (name, value) in [("health_listen", "127.0.0.1:9"), ("log_format", "text")] {
        expected.fields.insert(name.into(), value.into());
    }
    assert_eq!(started(&settings), [expected]);
    Ok(())
}

#[tokio::test(start_paused = true)]
async fn an_event_that_is_not_recorded_says_why_and_no_check_failed() -> TestResult {
    let (logs, _guard) = Logs::capture();
    let passed = "the wait for it passed";
    for (mode, why) in [
        (Mode::Fails, "down"),
        (Mode::NeverAnswers, passed),
        (Mode::RecordsAndNeverAnswers, passed),
    ] {
        let service = files()?.serve(FakeEvents::new(mode));
        for (caller, answer) in [
            ("billing", Answer::Unavailable),
            ("mallory", Answer::Refused),
        ] {
            let answered = service.answer(request(caller, about_bob())).await;
            assert_eq!(answered, answer);
            let expected = request_failed("request-1", GIVEN_TRACE, "event", why);
            assert_eq!(logs.take(), [expected], "{mode:?}");
        }
    }
    Ok(())
}

#[derive(Clone)]
struct PanicsLater {
    waiting: Arc<watch::Sender<bool>>,
    open: Arc<watch::Sender<bool>>,
}

impl EventStore<RefusedRequest> for PanicsLater {
    async fn record(&self, _: &Event<RefusedRequest>) -> Result<(), Unrecorded> {
        Ok(())
    }
}

impl EventStore<RequestRecord> for PanicsLater {
    async fn record(&self, event: &Event<RequestRecord>) -> Result<(), Unrecorded> {
        self.waiting.send_replace(true);
        drop(self.open.subscribe().wait_for(|open| *open).await);
        Panics.record(event).await
    }
}

#[tokio::test]
async fn a_panic_is_logged_when_the_caller_has_gone_away() -> TestResult {
    let (logs, _guard) = Logs::capture();
    let flag = || Arc::new(watch::Sender::new(false));
    let store = PanicsLater {
        waiting: flag(),
        open: flag(),
    };
    let rig = rig_of(world()?, store.clone(), 10)?;
    let mut waiting = store.waiting.subscribe();
    tokio::select! {
        status = rig.ask(Some(GIVEN_TRACE)) => {
            return Err(format!("answered: {}", status?).into());
        }
        held = waiting.wait_for(|waiting| *waiting) => {
            held?;
        }
    }
    assert_eq!(logs.take(), []);
    store.open.send_replace(true);
    settle().await;
    assert_eq!(logs.take(), [panicked("id-1", GIVEN_TRACE)]);
    Ok(())
}
