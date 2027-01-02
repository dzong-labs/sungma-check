use serde::{Serialize, Serializer};
use sungma_check::{Identity, Question};
use time::OffsetDateTime;

use crate::eventing::TraceId;

#[derive(Clone, PartialEq, Eq, Hash, Debug, Serialize)]
pub struct RequestId(pub String);

#[derive(Clone, PartialEq, Eq, Hash, Debug, Serialize)]
pub struct ClientId(pub String);

#[derive(Clone, PartialEq, Eq, Debug, Serialize)]
pub struct Caller {
    #[serde(serialize_with = "identity_text")]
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

fn identity_text<S: Serializer>(identity: &Identity, serializer: S) -> Result<S::Ok, S::Error> {
    serializer.serialize_str(identity.as_str())
}
