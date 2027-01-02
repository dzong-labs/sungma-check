#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ErrorCode {
    MalformedRequest,
    InvalidSubjectToken,
    InvalidBearerToken,
    NotAChecker,
    RequestTooLarge,
    RateLimited,
    Failed,
    FloorAhead,
    Unavailable,
}

impl ErrorCode {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            Self::MalformedRequest => "malformed_request",
            Self::InvalidSubjectToken => "invalid_subject_token",
            Self::InvalidBearerToken => "invalid_bearer_token",
            Self::NotAChecker => "not_a_checker",
            Self::RequestTooLarge => "request_too_large",
            Self::RateLimited => "rate_limited",
            Self::Failed => "failed",
            Self::FloorAhead => "floor_ahead",
            Self::Unavailable => "unavailable",
        }
    }
}
