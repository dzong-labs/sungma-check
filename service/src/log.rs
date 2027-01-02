use std::fmt::Display;

use sungma_check::{CheckError, Reason};
use tracing::{error, info, warn};

use crate::{RequestId, eventing::TraceId, settings::Settings, tokens::Url};

const REQUEST_FAILED: &str = "a request failed";

pub(crate) fn failed(id: &RequestId, trace_id: TraceId, what: &str, error: &dyn Display) {
    error!(request_id = %id.0, %trace_id, failed = what, %error, "{REQUEST_FAILED}");
}

pub(crate) fn check_failed(id: &RequestId, trace_id: TraceId, check: &str, error: &CheckError) {
    if error
        .reasons
        .iter()
        .any(|reason| *reason != Reason::TokenAhead)
    {
        failed(id, trace_id, check, error);
    }
}

pub(crate) fn panicked(id: &RequestId, trace_id: TraceId) {
    error!(request_id = %id.0, %trace_id, failed = "panic", "{REQUEST_FAILED}");
}

pub(crate) fn fetch_failed(error: &dyn Display) {
    warn!(%error, "a fetch of the signing keys failed");
}

pub(crate) fn fetch_works_again() {
    info!("a fetch of the signing keys works again");
}

pub(crate) fn unreached(dependency: &str, error: &dyn Display) {
    warn!(dependency, %error, "a dependency is not reached");
}

impl Settings {
    pub fn log_at_start(&self) {
        let tokens = &self.tokens;
        let jwks_url = tokens
            .jwks_url
            .as_ref()
            .map_or_else(|| "from discovery".into(), without_secrets);
        info!(
            version = env!("CARGO_PKG_VERSION"),
            issuer = %tokens.issuer,
            audience = %tokens.audience,
            %jwks_url,
            algorithms = ?tokens.algorithms,
            clock_skew = ?tokens.clock_skew,
            jwks_max_age = ?tokens.jwks_max_age,
            jwks_refetch = ?tokens.jwks_refetch,
            jwks_retry = ?tokens.jwks_retry,
            jwks_timeout = ?tokens.jwks_timeout,
            event_wait = ?self.event_wait,
            health_wait = ?self.health_wait,
            rate_limit.requests_per_second = self.rate_limit.requests_per_second.get(),
            rate_limit.clients = self.rate_limit.clients.len(),
            "the service started"
        );
    }
}

fn without_secrets(address: &Url) -> String {
    let mut address = address.clone();
    let _ = address.set_username("");
    let _ = address.set_password(None);
    address.set_query(None);
    address.set_fragment(None);
    address.into()
}
