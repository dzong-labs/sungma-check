use std::net::IpAddr;

use serde::{Serialize, Serializer};
use sungma_check::Identity;
use time::OffsetDateTime;

use crate::{Caller, Checked, Filtered, Request, RequestId, eventing::rfc3339};

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RequestRecord {
    pub request: Request,
    pub filter: Filtered,
    pub result: Option<Checked>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum RefusedCause {
    MalformedRequest,
    RequestTooLarge,
    InvalidSubjectToken,
    UncheckedSubjectToken,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize)]
pub struct RefusedRequest {
    pub request: KnownRequest,
    pub cause: RefusedCause,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize)]
pub struct KnownRequest {
    pub id: RequestId,
    #[serde(serialize_with = "rfc3339")]
    pub received_at: OffsetDateTime,
    pub caller: Caller,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize)]
pub struct UnauthenticatedRequest {
    pub request: UnknownRequest,
    pub cause: &'static str,
    #[serde(serialize_with = "optional_identity")]
    pub identity: Option<Identity>,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize)]
pub struct UnknownRequest {
    pub id: RequestId,
    #[serde(serialize_with = "rfc3339")]
    pub received_at: OffsetDateTime,
    pub address: Option<IpAddr>,
}

fn optional_identity<S: Serializer>(
    identity: &Option<Identity>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    identity
        .as_ref()
        .map(Identity::as_str)
        .serialize(serializer)
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize)]
pub struct RefusedCounts {
    #[serde(serialize_with = "rfc3339")]
    pub from: OffsetDateTime,
    #[serde(serialize_with = "rfc3339")]
    pub to: OffsetDateTime,
    pub rate_limited: Vec<RateLimited>,
    pub unauthenticated: Vec<Unauthenticated>,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize)]
pub struct RateLimited {
    pub client_id: String,
    pub count: u64,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize)]
pub struct Unauthenticated {
    pub cause: &'static str,
    pub address: Option<IpAddr>,
    pub count: u64,
}
