use std::{sync::Arc, time::Duration};

use axum::{
    Router,
    extract::State,
    http::StatusCode,
    middleware::map_response,
    response::{IntoResponse, Response},
    routing::get,
};
use serde::Serialize;
use sungma_check::HeadReader;
use tokio::{join, time::timeout};

use super::{reply::json, route::no_store};
use crate::{
    Clock,
    eventing::ReachableStore,
    tokens::{KeyFetcher, KeyState, Validator},
};

#[derive(Clone, Copy, PartialEq, Eq, Serialize)]
enum Health {
    Healthy,
    Degraded,
    Unhealthy,
}

impl Health {
    fn of(reached: bool) -> Self {
        if reached {
            Self::Healthy
        } else {
            Self::Unhealthy
        }
    }
}

#[derive(Serialize)]
struct Dependencies {
    store: Health,
    identity_provider: Health,
    event_store: Health,
}

#[derive(Serialize)]
struct Report {
    status: Health,
    version: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    dependencies: Option<Dependencies>,
}

impl Report {
    fn new(status: Health, dependencies: Option<Dependencies>) -> Self {
        Self {
            status,
            version: env!("CARGO_PKG_VERSION"),
            dependencies,
        }
    }
}

impl IntoResponse for Report {
    fn into_response(self) -> Response {
        let status = if self.status == Health::Unhealthy {
            StatusCode::SERVICE_UNAVAILABLE
        } else {
            StatusCode::OK
        };
        json(status, &self)
    }
}

struct Watched<H, K, C, E> {
    store: H,
    validator: Arc<Validator<K, C>>,
    events: Arc<E>,
    wait: Duration,
}

type Served<H, K, C, E> = State<Arc<Watched<H, K, C, E>>>;

pub fn health_router<H, K, C, E>(
    store: H,
    validator: Arc<Validator<K, C>>,
    events: Arc<E>,
    wait: Duration,
) -> Router
where
    H: HeadReader + Send + Sync + 'static,
    K: KeyFetcher + Send + Sync + 'static,
    C: Clock + Send + Sync + 'static,
    E: ReachableStore + Send + Sync + 'static,
{
    let watched = Arc::new(Watched {
        store,
        validator,
        events,
        wait,
    });
    Router::new()
        .route("/health/liveness", get(liveness))
        .route(
            "/health/readiness",
            get(readiness::<H, K, C, E>).with_state(watched),
        )
        .layer(map_response(no_store))
}

async fn liveness() -> Report {
    Report::new(Health::Healthy, None)
}

async fn readiness<H, K, C, E>(State(watched): Served<H, K, C, E>) -> Report
where
    H: HeadReader + Send + Sync + 'static,
    K: KeyFetcher + Send + Sync + 'static,
    C: Clock + Send + Sync + 'static,
    E: ReachableStore + Send + Sync + 'static,
{
    let (head, events) = join!(
        timeout(watched.wait, watched.store.head()),
        timeout(watched.wait, watched.events.reach()),
    );
    let store = Health::of(matches!(head, Ok(Ok(_))));
    let event_store = Health::of(events == Ok(true));
    let (identity_provider, keys) = match watched.validator.key_state() {
        KeyState::Fresh => (Health::Healthy, Health::Healthy),
        KeyState::Failing(_) => (Health::Unhealthy, Health::Degraded),
        KeyState::Unusable(_) => (Health::Unhealthy, Health::Unhealthy),
    };
    let status = if store == Health::Healthy && event_store == Health::Healthy {
        keys
    } else {
        Health::Unhealthy
    };
    let dependencies = Dependencies {
        store,
        identity_provider,
        event_store,
    };
    Report::new(status, Some(dependencies))
}
