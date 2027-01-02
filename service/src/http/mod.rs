mod body;
mod health;
mod limiter;
mod reply;
mod route;
mod trace;

use axum::http::{HeaderMap, HeaderName};

pub use health::health_router;
pub use limiter::Limiter;
pub use route::{Sources, router};
pub use trace::{RandomTraceIds, TraceIds};

fn only<'a>(headers: &'a HeaderMap, name: &HeaderName) -> Option<&'a str> {
    let mut values = headers.get_all(name).iter();
    let first = values.next()?;
    values
        .next()
        .is_none()
        .then(|| first.to_str().ok())
        .flatten()
}
