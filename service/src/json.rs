use serde::{Serialize, Serializer};
use sungma_check::{
    Fact, NamedResource, NamedSubject, NamedSubjectset, Reason, Resource, Revision, Subject,
    Subjectset, Verdict,
};
use time::OffsetDateTime;

use crate::{
    Caller, Checked, Filtered, RefusedCounts, RefusedRequest, Request, RequestRecord,
    UnauthenticatedRequest,
    eventing::{Payload, rfc3339},
};

impl Payload for RefusedRequest {
    const TYPE: &'static str = "sungma.check.refused_request";
    const SCHEMA_VERSION: u32 = 1;
}

impl Payload for UnauthenticatedRequest {
    const TYPE: &'static str = "sungma.check.unauthenticated_request";
    const SCHEMA_VERSION: u32 = 1;
}

impl Payload for RefusedCounts {
    const TYPE: &'static str = "sungma.check.refused_counts";
    const SCHEMA_VERSION: u32 = 1;
}

impl Payload for RequestRecord {
    const TYPE: &'static str = "sungma.check.request";
    const SCHEMA_VERSION: u32 = 1;
}

impl Serialize for RequestRecord {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let data = DataJson {
            request: RequestJson::from(&self.request),
            filter: FilterJson::from(&self.filter),
            result: self.result.as_ref().map(OutcomeJson::from),
        };
        data.serialize(serializer)
    }
}

#[derive(Serialize)]
struct DataJson<'a> {
    request: RequestJson<'a>,
    filter: FilterJson,
    result: Option<OutcomeJson>,
}

#[derive(Serialize)]
struct RequestJson<'a> {
    id: &'a str,
    #[serde(serialize_with = "rfc3339")]
    received_at: OffsetDateTime,
    caller: &'a Caller,
    question: QuestionJson<'a>,
}

#[derive(Serialize)]
struct QuestionJson<'a> {
    set: SetJson<&'a str, &'a str>,
    subject: SubjectJson<&'a str, &'a str>,
    floor: Option<String>,
}

#[derive(Serialize)]
struct ResourceJson<N, I> {
    namespace: N,
    id: I,
}

#[derive(Serialize)]
struct SetJson<N, I> {
    namespace: N,
    id: I,
    relation: N,
}

#[derive(Serialize)]
#[serde(rename_all = "snake_case")]
enum SubjectJson<N, I> {
    Identity(N),
    Subjectset(SetJson<N, I>),
    ResourceMember(ResourceJson<N, I>),
}

#[derive(Serialize)]
struct FactJson {
    set: SetJson<u32, String>,
    subject: SubjectJson<u32, String>,
}

#[derive(Serialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
enum OutcomeJson {
    Member {
        revision: String,
        grounds: Vec<FactJson>,
    },
    NotMember {
        revision: String,
        reason: Option<&'static str>,
    },
    Error {
        revision: Option<String>,
        reasons: Vec<&'static str>,
        retry: bool,
    },
    Unasked {
        revision: Option<String>,
        cause: Option<&'static str>,
    },
}

#[derive(Serialize)]
struct FilterJson {
    #[serde(flatten)]
    outcome: OutcomeJson,
    #[serde(skip_serializing_if = "Option::is_none")]
    epoch: Option<String>,
}

fn revision(revision: Revision) -> String {
    revision.0.to_string()
}

fn reason(reason: Reason) -> &'static str {
    match reason {
        Reason::FailedRead => "failed_read",
        Reason::BadData => "bad_data",
        Reason::TokenAhead => "floor_ahead",
        Reason::Limit => "limit",
        Reason::Contradictory => "contradictory",
        Reason::NotDefined => "not_defined",
    }
}

impl<'a> From<&'a Request> for RequestJson<'a> {
    fn from(request: &'a Request) -> Self {
        let question = &request.question;
        Self {
            id: &request.id.0,
            received_at: request.received_at,
            caller: &request.caller,
            question: QuestionJson {
                set: SetJson::from(&question.set),
                subject: SubjectJson::from(&question.subject),
                floor: question.floor.map(revision),
            },
        }
    }
}

impl<'a> From<&'a NamedResource> for ResourceJson<&'a str, &'a str> {
    fn from(resource: &'a NamedResource) -> Self {
        Self {
            namespace: resource.namespace.as_str(),
            id: resource.id.as_str(),
        }
    }
}

impl<'a> From<&'a NamedSubjectset> for SetJson<&'a str, &'a str> {
    fn from(set: &'a NamedSubjectset) -> Self {
        Self {
            namespace: set.resource.namespace.as_str(),
            id: set.resource.id.as_str(),
            relation: set.relation.as_str(),
        }
    }
}

impl<'a> From<&'a NamedSubject> for SubjectJson<&'a str, &'a str> {
    fn from(subject: &'a NamedSubject) -> Self {
        match subject {
            NamedSubject::Identity(identity) => Self::Identity(identity.as_str()),
            NamedSubject::Subjectset(set) => Self::Subjectset(set.into()),
            NamedSubject::ResourceMember(resource) => Self::ResourceMember(resource.into()),
        }
    }
}

impl From<&Resource> for ResourceJson<u32, String> {
    fn from(resource: &Resource) -> Self {
        Self {
            namespace: resource.namespace.0,
            id: resource.id.0.to_string(),
        }
    }
}

impl From<&Subjectset> for SetJson<u32, String> {
    fn from(set: &Subjectset) -> Self {
        Self {
            namespace: set.resource.namespace.0,
            id: set.resource.id.0.to_string(),
            relation: set.relation.0,
        }
    }
}

impl From<&Subject> for SubjectJson<u32, String> {
    fn from(subject: &Subject) -> Self {
        match subject {
            Subject::Identity(identity) => Self::Identity(identity.0),
            Subject::Subjectset(set) => Self::Subjectset(set.into()),
            Subject::ResourceMember(resource) => Self::ResourceMember(resource.into()),
        }
    }
}

impl From<&Fact> for FactJson {
    fn from(fact: &Fact) -> Self {
        Self {
            set: SetJson::from(&fact.set),
            subject: SubjectJson::from(&fact.subject),
        }
    }
}

impl From<&Checked> for OutcomeJson {
    fn from(checked: &Checked) -> Self {
        match checked {
            Ok(decision) => match &decision.verdict {
                Verdict::Member(grounds) => Self::Member {
                    revision: revision(decision.revision),
                    grounds: grounds.iter().map(FactJson::from).collect(),
                },
                Verdict::NotMember => Self::NotMember {
                    revision: revision(decision.revision),
                    reason: decision.reason.map(reason),
                },
            },
            Err(error) => Self::Error {
                revision: error.revision.map(revision),
                reasons: error.reasons.iter().copied().map(reason).collect(),
                retry: error.retry(),
            },
        }
    }
}

impl From<&Filtered> for FilterJson {
    fn from(filtered: &Filtered) -> Self {
        let (outcome, epoch) = match filtered {
            Filtered::Checked { epoch, result } => {
                (OutcomeJson::from(result), Some(revision(*epoch)))
            }
            Filtered::NotLive(at) => {
                let outcome = OutcomeJson::Unasked {
                    revision: Some(revision(*at)),
                    cause: Some("not_live"),
                };
                (outcome, None)
            }
            Filtered::Unread(error) => {
                let outcome = OutcomeJson::Unasked {
                    revision: error.revision.map(revision),
                    cause: error.reasons.first().copied().map(reason),
                };
                (outcome, None)
            }
        };
        Self { outcome, epoch }
    }
}
