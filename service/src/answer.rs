use sungma_check::{CheckError, Revision, Verdict};

use crate::{Checked, eventing::Unrecorded};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Answer {
    Member(Revision),
    NotMember(Revision),
    Error { retry: bool },
    Refused,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Answered {
    pub answer: Answer,
    pub failure: Option<CheckError>,
    pub unrecorded: Option<Unrecorded>,
}

impl Answer {
    pub(crate) fn of(result: &Checked) -> Self {
        match result {
            Ok(decision) => match decision.verdict {
                Verdict::Member(_) => Self::Member(decision.revision),
                Verdict::NotMember => Self::NotMember(decision.revision),
            },
            Err(error) => Self::from(error),
        }
    }

    pub(crate) fn unrecorded(self) -> Self {
        match self {
            Self::Refused => Self::Refused,
            Self::Member(_) | Self::NotMember(_) | Self::Error { .. } => {
                Self::Error { retry: true }
            }
        }
    }
}

impl From<&CheckError> for Answer {
    fn from(error: &CheckError) -> Self {
        Self::Error {
            retry: error.retry(),
        }
    }
}
