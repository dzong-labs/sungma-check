use std::{error::Error, fmt, future::Future, sync::Arc};

use serde::{Serialize, Serializer, ser};
use time::{OffsetDateTime, format_description::well_known::Rfc3339};

pub trait Payload: Serialize {
    const TYPE: &'static str;
    const SCHEMA_VERSION: u32;
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TraceId(pub u128);

pub trait TraceIds {
    fn next(&self) -> TraceId;
}

#[derive(Clone, Copy, Default, Debug)]
pub struct RandomTraceIds;

impl TraceIds for RandomTraceIds {
    fn next(&self) -> TraceId {
        let mut bytes = [0; 16];
        let _ = getrandom::fill(&mut bytes);
        TraceId(u128::from_be_bytes(bytes).max(1))
    }
}

impl fmt::Display for TraceId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:032x}", self.0)
    }
}

impl Serialize for TraceId {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(self)
    }
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize)]
pub struct Origin {
    pub service: String,
    pub version: String,
    pub node: String,
    pub process: String,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize)]
pub struct Source {
    #[serde(flatten)]
    pub origin: Origin,
    pub run: String,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize)]
pub struct Envelope {
    pub id: String,
    #[serde(rename = "type")]
    pub event_type: &'static str,
    pub schema_version: u32,
    pub source: Arc<Source>,
    pub sequence: u64,
    #[serde(rename = "time", serialize_with = "rfc3339")]
    pub recorded_at: OffsetDateTime,
    pub trace_id: TraceId,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize)]
pub struct Event<P> {
    #[serde(flatten)]
    pub envelope: Envelope,
    pub data: P,
}

pub fn rfc3339<S: Serializer>(at: &OffsetDateTime, serializer: S) -> Result<S::Ok, S::Error> {
    let text = at.format(&Rfc3339).map_err(ser::Error::custom)?;
    serializer.serialize_str(&text)
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Unrecorded(pub String);

impl fmt::Display for Unrecorded {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "the event was not recorded: {}", self.0)
    }
}

impl Error for Unrecorded {}

pub trait ReachableStore {
    fn reach(&self) -> impl Future<Output = Result<(), Unrecorded>> + Send;
}

pub trait EventStore<P> {
    fn record(&self, event: &Event<P>) -> impl Future<Output = Result<(), Unrecorded>> + Send;
}
