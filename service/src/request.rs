use sungma_check::{Identity, Question};
use time::OffsetDateTime;

use crate::eventing::TraceId;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct RequestId(pub String);

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct ClientId(pub String);

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Caller {
    pub identity: Identity,
    pub client_id: ClientId,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Request {
    pub id: RequestId,
    pub received_at: OffsetDateTime,
    pub trace_id: TraceId,
    pub caller: Caller,
    pub question: Question,
}
