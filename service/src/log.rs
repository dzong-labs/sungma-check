use std::{fmt::Display, net::SocketAddr, panic};

use axum::http::HeaderName;
use sungma_check::CheckError;
use tracing::{error, info, warn};

use crate::{Answer, RequestId, eventing::TraceId, settings::Settings, tokens::Url};

const REQUEST_FAILED: &str = "a request failed";

pub(crate) fn failed(id: &RequestId, trace_id: TraceId, what: &str, error: &dyn Display) {
    error!(request_id = %id.0, %trace_id, failed = what, %error, "{REQUEST_FAILED}");
}

pub(crate) fn check_failed(id: &RequestId, trace_id: TraceId, check: &str, error: &CheckError) {
    if Answer::from(error) != Answer::FloorAhead {
        failed(id, trace_id, check, error);
    }
}

pub(crate) fn panicked(id: &RequestId, trace_id: TraceId) {
    error!(request_id = %id.0, %trace_id, failed = "panic", "{REQUEST_FAILED}");
}

pub(crate) fn counts_unrecorded(trace_id: TraceId, error: &dyn Display) {
    error!(%trace_id, %error, "the counts of refused requests were not recorded");
}

pub(crate) fn fetch_failed(error: &dyn Display) {
    warn!(%error, "a fetch of the signing keys failed");
}

pub(crate) fn fetch_works_again() {
    info!("a fetch of the signing keys works again");
}

pub(crate) fn listening(address: SocketAddr, health_address: Option<SocketAddr>) {
    let health_address = health_address.unwrap_or(address);
    info!(%address, %health_address, "the service is listening");
}

pub(crate) fn not_accepted(error: &dyn Display) {
    error!(%error, "a connection could not be accepted");
}

pub fn leave_out_panic_text() {
    panic::set_hook(Box::new(|panic| {
        let location = panic.location();
        let file = location.map_or("unknown", panic::Location::file);
        let line = location.map_or(0, panic::Location::line);
        error!(file, line, "a thread panicked");
    }));
}

pub(crate) fn task_ended(task: &str) {
    error!(task, "a task of the service ended, so the service stops");
}

pub(crate) fn stopping() {
    info!("the service is stopping");
}

pub(crate) fn still_in_flight() {
    warn!("requests were still in flight when the wait for them ended");
}

pub(crate) fn stopped() {
    info!("the service stopped");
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
            refused.count_interval = ?self.refused.count_interval,
            refused.addresses = self.refused.addresses.get(),
            refused.events = self.refused.events.get(),
            address_header = self.address_header.as_ref().map_or("none", HeaderName::as_str),
            listen = %self.listen,
            health_listen = %self.health_listen.unwrap_or(self.listen),
            events_file = %self.events_file.display(),
            refused.events_file = %self.refused_events_file.display(),
            log_format = self.log_format.name(),
            depth_limit = self.depth_limit.0,
            request_wait = ?self.request_wait,
            stop_wait = ?self.stop_wait,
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
