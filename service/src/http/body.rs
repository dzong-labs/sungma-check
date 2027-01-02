use std::{fmt, time::Duration};

use axum::{
    body::{Body, Bytes},
    http::{header::CONTENT_TYPE, request::Parts},
};
use http_body_util::{BodyExt, LengthLimitError, Limited};
use serde_json::Value;
use sungma_check::{Name, NamedResource, NamedSubjectset, ResourceName, Revision};
use tokio::time::timeout;

use super::{only, reply::Outcome};
use crate::object::Object;

const LARGEST_REQUEST: usize = 16 * 1024;
const LONGEST_NAMESPACE: usize = 256;
const LONGEST_RELATION: usize = 64;
const LONGEST_RESOURCE_ID: usize = 512;

pub(super) struct Asked {
    pub(super) set: NamedSubjectset,
    pub(super) subject_token: String,
    pub(super) floor: Option<Revision>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Fault {
    Unread,
    ContentType,
    NotAnObject,
    UnknownField,
    SetType,
    SubjectTokenType,
    SetForm,
    Namespace,
    ResourceId,
    Relation,
    Revision,
}

impl fmt::Display for Fault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Unread => "the body could not be read",
            Self::ContentType => "the content type is not application/json",
            Self::NotAnObject => "the body is not one JSON object that gives each field once",
            Self::UnknownField => "the body has an unknown field",
            Self::SetType => "set is missing or not a string",
            Self::SubjectTokenType => "subject_token is missing or not a string",
            Self::SetForm => "set is not namespace:id#relation",
            Self::Namespace => "the namespace name in set breaks the grammar or its limit",
            Self::ResourceId => "the resource id in set breaks the grammar or its limit",
            Self::Relation => "the relation name in set breaks the grammar or its limit",
            Self::Revision => "revision is not a revision token",
        })
    }
}

pub(super) async fn read(head: &Parts, body: Body, wait: Duration) -> Result<Asked, Outcome> {
    let bytes = within_limit(head, body, wait).await?;
    if !is_json(head) {
        return Err(Outcome::Malformed(Fault::ContentType));
    }
    parse(&bytes).map_err(Outcome::Malformed)
}

async fn within_limit(head: &Parts, body: Body, wait: Duration) -> Result<Bytes, Outcome> {
    let room = LARGEST_REQUEST
        .checked_sub(head_size(head))
        .ok_or(Outcome::TooLarge)?;
    match timeout(wait, Limited::new(body, room).collect()).await {
        Ok(Ok(collected)) => Ok(collected.to_bytes()),
        Ok(Err(error)) if error.is::<LengthLimitError>() => Err(Outcome::TooLarge),
        Ok(Err(_)) | Err(_) => Err(Outcome::Malformed(Fault::Unread)),
    }
}

fn head_size(head: &Parts) -> usize {
    let request_line =
        head.method.as_str().len() + head.uri.to_string().len() + "  HTTP/1.1\r\n".len();
    let headers: usize = head
        .headers
        .iter()
        .map(|(name, value)| name.as_str().len() + value.len() + ": \r\n".len())
        .sum();
    request_line + headers + "\r\n".len()
}

fn is_json(head: &Parts) -> bool {
    only(&head.headers, &CONTENT_TYPE)
        .and_then(|value| value.split(';').next())
        .is_some_and(|given| given.trim().eq_ignore_ascii_case("application/json"))
}

fn parse(bytes: &[u8]) -> Result<Asked, Fault> {
    let Object(mut fields) = serde_json::from_slice(bytes).map_err(|_| Fault::NotAnObject)?;
    let set = fields.remove("set");
    let subject_token = fields.remove("subject_token");
    let revision = fields.remove("revision");
    if !fields.is_empty() {
        return Err(Fault::UnknownField);
    }
    let Some(Value::String(set)) = set else {
        return Err(Fault::SetType);
    };
    let Some(Value::String(subject_token)) = subject_token else {
        return Err(Fault::SubjectTokenType);
    };
    let floor = match revision {
        None => None,
        Some(Value::String(text)) => Some(token(&text).ok_or(Fault::Revision)?),
        Some(_) => return Err(Fault::Revision),
    };
    Ok(Asked {
        set: subjectset(&set)?,
        subject_token,
        floor,
    })
}

fn token(text: &str) -> Option<Revision> {
    let digits = text.bytes().all(|byte| byte.is_ascii_digit());
    text.parse().ok().filter(|_| digits).map(Revision)
}

fn subjectset(text: &str) -> Result<NamedSubjectset, Fault> {
    let (namespace, rest) = text.split_once(':').ok_or(Fault::SetForm)?;
    let (id, relation) = rest.rsplit_once('#').ok_or(Fault::SetForm)?;
    if namespace.len() > LONGEST_NAMESPACE || !namespace.split('.').all(is_segment) {
        return Err(Fault::Namespace);
    }
    if id.is_empty()
        || id.len() > LONGEST_RESOURCE_ID
        || !id.bytes().all(|byte| byte.is_ascii_graphic())
    {
        return Err(Fault::ResourceId);
    }
    if relation.len() > LONGEST_RELATION || !is_relation(relation) {
        return Err(Fault::Relation);
    }
    Ok(NamedSubjectset {
        resource: NamedResource {
            namespace: Name::new(namespace),
            id: ResourceName::new(id),
        },
        relation: Name::new(relation),
    })
}

fn is_name(text: &str) -> bool {
    let mut bytes = text.bytes();
    bytes
        .next()
        .is_some_and(|first| first.is_ascii_alphabetic() || first == b'_')
        && bytes.all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
}

fn is_segment(text: &str) -> bool {
    is_name(text) && !text.eq_ignore_ascii_case("this")
}

fn is_relation(text: &str) -> bool {
    is_segment(text)
        && !["namespace", "theory"]
            .iter()
            .any(|keyword| text.eq_ignore_ascii_case(keyword))
}
