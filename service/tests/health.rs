mod common;
mod issuer;

use std::{
    num::NonZeroU32,
    sync::{
        Arc, Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    time::Duration,
};

use axum::{
    Router,
    body::{Body, to_bytes},
    http::{Request, StatusCode, header},
};
use common::{FakeEvents, Numbered, files, held, recorder};
use issuer::{AUDIENCE, FakeKeys, ISSUER, ManualClock, Signer, TestResult, claims};
use serde_json::{Value, json};
use sungma_check::{HeadReader, ReadError, Revision, testkit::down};
use sungma_check_service::{
    eventing::ReachableStore,
    http::{Limiter, RandomTraceIds, Sources, health_router, router},
    settings::RateLimit,
    tokens::{Settings, Validator},
};
use tokio::time::Instant;
use tower::ServiceExt;

const WAIT: Duration = Duration::from_secs(3);
const HOUR: Duration = Duration::from_secs(3600);
const VERSION: &str = env!("CARGO_PKG_VERSION");

#[derive(Clone, Copy, Default)]
enum State {
    #[default]
    Up,
    Down,
    Silent,
}

#[derive(Clone, Default)]
struct Dependency {
    state: Arc<Mutex<State>>,
    asked: Arc<AtomicUsize>,
}

impl Dependency {
    fn set(&self, state: State) {
        *held(&self.state) = state;
    }

    fn asked(&self) -> usize {
        self.asked.load(Ordering::Relaxed)
    }

    async fn up(&self) -> bool {
        self.asked.fetch_add(1, Ordering::Relaxed);
        let state = *held(&self.state);
        match state {
            State::Up => true,
            State::Down => false,
            State::Silent => std::future::pending().await,
        }
    }
}

impl HeadReader for Dependency {
    async fn head(&self) -> Result<Revision, ReadError> {
        if self.up().await {
            Ok(Revision(10))
        } else {
            Err(down())
        }
    }
}

impl ReachableStore for Dependency {
    async fn reach(&self) -> bool {
        self.up().await
    }
}

struct Rig {
    router: Router,
    validator: Arc<Validator<FakeKeys, ManualClock>>,
    store: Dependency,
    events: Dependency,
    keys: FakeKeys,
    clock: ManualClock,
    signer: Signer,
}

struct Got {
    status: StatusCode,
    cache: Option<String>,
    content_type: Option<String>,
    body: Value,
}

fn rig() -> TestResult<Rig> {
    let signer = Signer::new("k1")?;
    let keys = FakeKeys::new(&[&signer]);
    let clock = ManualClock::default();
    let settings = Settings::new(ISSUER.into(), AUDIENCE.into());
    let validator = Arc::new(Validator::new(settings, keys.clone(), clock.clone()));
    let store = Dependency::default();
    let events = Dependency::default();
    let router = health_router(
        store.clone(),
        Arc::clone(&validator),
        Arc::new(recorder(events.clone())),
        WAIT,
    );
    Ok(Rig {
        router,
        validator,
        store,
        events,
        keys,
        clock,
        signer,
    })
}

async fn send(router: &Router, request: Request<Body>) -> TestResult<Got> {
    let response = router.clone().oneshot(request).await?;
    let (parts, body) = response.into_parts();
    let header = |name| {
        let value = parts.headers.get(name)?.to_str().ok()?;
        Some(value.to_owned())
    };
    let bytes = to_bytes(body, usize::MAX).await?;
    Ok(Got {
        status: parts.status,
        cache: header(header::CACHE_CONTROL),
        content_type: header(header::CONTENT_TYPE),
        body: serde_json::from_slice(&bytes).unwrap_or(Value::Null),
    })
}

async fn get(router: &Router, path: &str) -> TestResult<Got> {
    send(router, Request::get(path).body(Body::empty())?).await
}

fn assert_reply(got: &Got, status: StatusCode, body: &Value) {
    assert_eq!(got.status, status, "{}", got.body);
    assert_eq!(&got.body, body);
    assert_eq!(got.cache.as_deref(), Some("no-store"));
    assert_eq!(got.content_type.as_deref(), Some("application/json"));
}

fn report(status: &str, store: &str, identity_provider: &str, event_store: &str) -> Value {
    json!({
        "status": status,
        "version": VERSION,
        "dependencies": {
            "store": store,
            "identity_provider": identity_provider,
            "event_store": event_store,
        },
    })
}

fn all_healthy() -> Value {
    report("Healthy", "Healthy", "Healthy", "Healthy")
}

impl Rig {
    async fn readiness(&self) -> TestResult<Got> {
        get(&self.router, "/health/readiness").await
    }

    async fn with_keys() -> TestResult<Self> {
        let rig = rig()?;
        rig.validator.refresh_due().await?;
        Ok(rig)
    }
}

#[tokio::test]
async fn liveness_is_healthy_and_asks_nothing() -> TestResult {
    let rig = rig()?;
    rig.store.set(State::Silent);
    rig.events.set(State::Silent);
    rig.keys.fail();
    let got = get(&rig.router, "/health/liveness").await?;
    let expected = json!({ "status": "Healthy", "version": VERSION });
    assert_reply(&got, StatusCode::OK, &expected);
    assert_eq!(
        (rig.store.asked(), rig.events.asked(), rig.keys.fetches()),
        (0, 0, 0)
    );
    Ok(())
}

#[tokio::test(start_paused = true)]
async fn readiness_is_healthy_when_every_dependency_is_reached() -> TestResult {
    let rig = Rig::with_keys().await?;
    let got = rig.readiness().await?;
    assert_reply(&got, StatusCode::OK, &all_healthy());
    assert_eq!((rig.store.asked(), rig.events.asked()), (1, 1));
    Ok(())
}

#[tokio::test(start_paused = true)]
async fn a_node_without_keys_is_unhealthy_and_readiness_fetches_none() -> TestResult {
    let rig = rig()?;
    let got = rig.readiness().await?;
    let expected = report("Unhealthy", "Healthy", "Unhealthy", "Healthy");
    assert_reply(&got, StatusCode::SERVICE_UNAVAILABLE, &expected);
    assert_eq!(rig.keys.fetches(), 0);
    Ok(())
}

#[tokio::test(start_paused = true)]
async fn e59_an_issuer_that_cannot_be_reached_degrades_the_node_until_its_keys_age() -> TestResult {
    let rig = Rig::with_keys().await?;
    rig.keys.fail();
    rig.clock.advance(HOUR * 3 / 4);
    assert!(rig.validator.refresh_due().await.is_err());
    let degraded = report("Degraded", "Healthy", "Unhealthy", "Healthy");
    assert_reply(&rig.readiness().await?, StatusCode::OK, &degraded);
    rig.clock.advance(HOUR / 4);
    let unhealthy = report("Unhealthy", "Healthy", "Unhealthy", "Healthy");
    let got = rig.readiness().await?;
    assert_reply(&got, StatusCode::SERVICE_UNAVAILABLE, &unhealthy);
    assert_eq!(rig.keys.fetches(), 2);
    Ok(())
}

#[tokio::test(start_paused = true)]
async fn a_dependency_that_fails_or_never_answers_makes_the_node_unhealthy() -> TestResult {
    let unhealthy = |store, event_store| report("Unhealthy", store, "Healthy", event_store);
    for (store, events, expected, waited) in [
        (
            State::Down,
            State::Up,
            unhealthy("Unhealthy", "Healthy"),
            Duration::ZERO,
        ),
        (
            State::Up,
            State::Down,
            unhealthy("Healthy", "Unhealthy"),
            Duration::ZERO,
        ),
        (
            State::Silent,
            State::Up,
            unhealthy("Unhealthy", "Healthy"),
            WAIT,
        ),
        (
            State::Up,
            State::Silent,
            unhealthy("Healthy", "Unhealthy"),
            WAIT,
        ),
        (
            State::Silent,
            State::Silent,
            unhealthy("Unhealthy", "Unhealthy"),
            WAIT,
        ),
    ] {
        let rig = Rig::with_keys().await?;
        rig.store.set(store);
        rig.events.set(events);
        let asked = Instant::now();
        let got = rig.readiness().await?;
        assert_reply(&got, StatusCode::SERVICE_UNAVAILABLE, &expected);
        let passed = asked.elapsed();
        assert!(
            passed >= waited && passed < waited + Duration::from_millis(10),
            "{passed:?}"
        );
        rig.store.set(State::Up);
        rig.events.set(State::Up);
        assert_reply(&rig.readiness().await?, StatusCode::OK, &all_healthy());
    }
    Ok(())
}

#[tokio::test]
async fn beside_check_health_takes_no_token_has_no_limit_and_no_event() -> TestResult {
    let rig = Rig::with_keys().await?;
    let events: FakeEvents = FakeEvents::default();
    let service = files()?.serve(events.clone());
    let limit = RateLimit {
        requests_per_second: NonZeroU32::MIN,
        clients: [].into(),
    };
    let sources = Sources {
        clock: rig.clock.clone(),
        ids: Numbered::default(),
        trace_ids: RandomTraceIds,
    };
    let check = router(
        Arc::new(service),
        Arc::clone(&rig.validator),
        Arc::new(Limiter::new(limit, rig.clock.clone())),
        sources,
    );
    let merged = check.merge(rig.router.clone());
    let token = rig.signer.sign(&claims())?;
    for _ in 0..3 {
        for authorization in [
            None,
            Some("Bearer nonsense".to_owned()),
            Some(format!("Bearer {token}")),
        ] {
            for path in ["/health/liveness", "/health/readiness"] {
                let mut request = Request::get(path);
                if let Some(value) = &authorization {
                    request = request.header(header::AUTHORIZATION, value);
                }
                let got = send(&merged, request.body(Body::empty())?).await?;
                assert_eq!(got.status, StatusCode::OK, "{path}");
            }
        }
    }
    assert_eq!(events.kept(), []);
    let check = Request::post("/check").body(Body::empty())?;
    assert_eq!(send(&merged, check).await?.status, StatusCode::UNAUTHORIZED);
    for path in ["/health/liveness", "/health/readiness"] {
        let post = Request::post(path).body(Body::empty())?;
        let got = send(&merged, post).await?;
        assert_eq!(got.status, StatusCode::METHOD_NOT_ALLOWED, "{path}");
    }
    Ok(())
}
