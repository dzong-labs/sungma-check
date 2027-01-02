use axum::http::{HeaderMap, HeaderName};

use super::only;
use crate::eventing::TraceId;

pub(super) fn given(headers: &HeaderMap) -> Option<TraceId> {
    let value = only(headers, &HeaderName::from_static("traceparent"))?;
    let mut parts = value.split('-');
    let version = hex(parts.next()?, 2)?;
    let trace = hex(parts.next()?, 32)?;
    let parent = hex(parts.next()?, 16)?;
    hex(parts.next()?, 2)?;
    let complete = version != 0 || parts.next().is_none();
    (version != 0xff && trace != 0 && parent != 0 && complete).then_some(TraceId(trace))
}

fn hex(text: &str, digits: usize) -> Option<u128> {
    let lowercase = text
        .bytes()
        .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'));
    u128::from_str_radix(text, 16)
        .ok()
        .filter(|_| lowercase && text.len() == digits)
}
