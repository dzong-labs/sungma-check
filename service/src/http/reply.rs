use axum::{
    http::{
        HeaderValue, StatusCode,
        header::{CONTENT_TYPE, RETRY_AFTER, WWW_AUTHENTICATE},
    },
    response::{IntoResponse, Response},
};
use serde::Serialize;
use sungma_check::Revision;

use super::body::Fault;
use crate::{Answer, Answered, tokens::TokenError};

const UNAVAILABLE: &str = "the service can't answer now; try again";
const FAILED: &str = "the service failed, and another try won't clear it";

pub(super) enum Outcome {
    Bearer(TokenError),
    TooLarge,
    Malformed(Fault),
    Subject(TokenError),
    Answered(Box<Answered>),
    Panicked,
}

#[derive(Default, Serialize)]
struct Reply {
    #[serde(skip_serializing_if = "Option::is_none")]
    request_id: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    verdict: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    revision: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<String>,
}

impl Reply {
    fn verdict(verdict: &'static str, revision: Revision) -> Self {
        Self {
            verdict: Some(verdict),
            revision: Some(revision.0.to_string()),
            ..Self::default()
        }
    }

    fn error(error: impl Into<String>) -> Self {
        Self {
            error: Some(error.into()),
            ..Self::default()
        }
    }

    fn send(&self, status: StatusCode) -> Response {
        json(status, self)
    }
}

pub(super) fn json(status: StatusCode, body: &impl Serialize) -> Response {
    let body = serde_json::to_vec(body).unwrap_or_default();
    let json = HeaderValue::from_static("application/json");
    (status, [(CONTENT_TYPE, json)], body).into_response()
}

pub(super) fn over_limit() -> Response {
    let mut response =
        Reply::error("the caller is over its rate limit").send(StatusCode::TOO_MANY_REQUESTS);
    let one_second = HeaderValue::from_static("1");
    response.headers_mut().insert(RETRY_AFTER, one_second);
    response
}

impl Outcome {
    pub(super) fn respond(self, request_id: String) -> Response {
        let (status, reply) = match &self {
            Self::Bearer(TokenError::Invalid { .. }) => (
                StatusCode::UNAUTHORIZED,
                Reply::error("there is no valid bearer token"),
            ),
            Self::Bearer(TokenError::CannotTell(_)) | Self::Subject(TokenError::CannotTell(_)) => {
                (StatusCode::SERVICE_UNAVAILABLE, Reply::error(UNAVAILABLE))
            }
            Self::TooLarge => (
                StatusCode::PAYLOAD_TOO_LARGE,
                Reply::error("the request is too large"),
            ),
            Self::Malformed(fault) => (
                StatusCode::BAD_REQUEST,
                Reply::error(format!("the request is malformed: {fault}")),
            ),
            Self::Subject(TokenError::Invalid { cause, .. }) => (
                StatusCode::BAD_REQUEST,
                Reply::error(format!("subject_token isn't valid: {cause}")),
            ),
            Self::Answered(answered) => match answered.answer {
                Answer::Member(revision) => (StatusCode::OK, Reply::verdict("member", revision)),
                Answer::NotMember(revision) => {
                    (StatusCode::OK, Reply::verdict("not_member", revision))
                }
                Answer::Refused => (
                    StatusCode::FORBIDDEN,
                    Reply::error(
                        "the caller isn't a checker of the relation, or no relation of the name is live",
                    ),
                ),
                Answer::Error { retry: true } => {
                    (StatusCode::SERVICE_UNAVAILABLE, Reply::error(UNAVAILABLE))
                }
                Answer::Error { retry: false } => {
                    (StatusCode::INTERNAL_SERVER_ERROR, Reply::error(FAILED))
                }
            },
            Self::Panicked => (StatusCode::INTERNAL_SERVER_ERROR, Reply::error(FAILED)),
        };
        let reply = Reply {
            request_id: Some(request_id),
            ..reply
        };
        let mut response = reply.send(status);
        if status == StatusCode::UNAUTHORIZED {
            let bearer = HeaderValue::from_static("Bearer");
            response.headers_mut().insert(WWW_AUTHENTICATE, bearer);
        }
        response
    }
}
