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
use crate::{Answer, ErrorCode, RefusedCause, tokens::TokenError};

const UNAVAILABLE: &str = "the service can't answer now; try again";
const FAILED: &str = "the service failed, and another try won't clear it";
const FLOOR_AHEAD: &str = "the revision is ahead of the latest; try again";

pub(super) enum Outcome {
    Bearer(TokenError),
    TooLarge,
    Malformed(Fault),
    Subject(TokenError),
    Answered(Answer),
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
    code: Option<&'static str>,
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

    fn error(code: ErrorCode, error: impl Into<String>) -> (StatusCode, Self) {
        let reply = Self {
            code: Some(code.as_str()),
            error: Some(error.into()),
            ..Self::default()
        };
        (status(code), reply)
    }

    fn send(&self, status: StatusCode) -> Response {
        json(status, self)
    }
}

fn status(code: ErrorCode) -> StatusCode {
    match code {
        ErrorCode::MalformedRequest | ErrorCode::InvalidSubjectToken => StatusCode::BAD_REQUEST,
        ErrorCode::InvalidBearerToken => StatusCode::UNAUTHORIZED,
        ErrorCode::NotAChecker => StatusCode::FORBIDDEN,
        ErrorCode::RequestTooLarge => StatusCode::PAYLOAD_TOO_LARGE,
        ErrorCode::RateLimited => StatusCode::TOO_MANY_REQUESTS,
        ErrorCode::Failed => StatusCode::INTERNAL_SERVER_ERROR,
        ErrorCode::FloorAhead | ErrorCode::Unavailable => StatusCode::SERVICE_UNAVAILABLE,
    }
}

pub(super) fn json(status: StatusCode, body: &impl Serialize) -> Response {
    let body = serde_json::to_vec(body).unwrap_or_default();
    let json = HeaderValue::from_static("application/json");
    (status, [(CONTENT_TYPE, json)], body).into_response()
}

pub(super) fn over_limit() -> Response {
    let (status, reply) = Reply::error(ErrorCode::RateLimited, "the caller is over its rate limit");
    let mut response = reply.send(status);
    let one_second = HeaderValue::from_static("1");
    response.headers_mut().insert(RETRY_AFTER, one_second);
    response
}

impl Outcome {
    pub(super) fn refusal(&self) -> Option<RefusedCause> {
        match self {
            Self::TooLarge => Some(RefusedCause::RequestTooLarge),
            Self::Malformed(_) => Some(RefusedCause::MalformedRequest),
            Self::Subject(TokenError::Invalid { .. }) => Some(RefusedCause::InvalidSubjectToken),
            Self::Subject(TokenError::CannotTell(_)) => Some(RefusedCause::UncheckedSubjectToken),
            Self::Bearer(_) | Self::Answered(_) | Self::Panicked => None,
        }
    }

    pub(super) fn respond(self, request_id: String) -> Response {
        let (status, reply) = match &self {
            Self::Bearer(TokenError::Invalid { .. }) => Reply::error(
                ErrorCode::InvalidBearerToken,
                "there is no valid bearer token",
            ),
            Self::Bearer(TokenError::CannotTell(_)) | Self::Subject(TokenError::CannotTell(_)) => {
                Reply::error(ErrorCode::Unavailable, UNAVAILABLE)
            }
            Self::TooLarge => Reply::error(ErrorCode::RequestTooLarge, "the request is too large"),
            Self::Malformed(fault) => Reply::error(
                ErrorCode::MalformedRequest,
                format!("the request is malformed: {fault}"),
            ),
            Self::Subject(TokenError::Invalid { cause, .. }) => Reply::error(
                ErrorCode::InvalidSubjectToken,
                format!("subject_token isn't valid: {cause}"),
            ),
            Self::Answered(answer) => match *answer {
                Answer::Member(revision) => (StatusCode::OK, Reply::verdict("member", revision)),
                Answer::NotMember(revision) => {
                    (StatusCode::OK, Reply::verdict("not_member", revision))
                }
                Answer::Refused => Reply::error(
                    ErrorCode::NotAChecker,
                    "the caller isn't a checker of the relation, or no relation of the name is live",
                ),
                Answer::FloorAhead => Reply::error(ErrorCode::FloorAhead, FLOOR_AHEAD),
                Answer::Unavailable => Reply::error(ErrorCode::Unavailable, UNAVAILABLE),
                Answer::Failed => Reply::error(ErrorCode::Failed, FAILED),
            },
            Self::Panicked => Reply::error(ErrorCode::Failed, FAILED),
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
