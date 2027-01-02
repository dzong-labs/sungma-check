use sungma_check::{CheckError, Reason, Revision, Verdict};

use crate::Checked;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Answer {
    Member(Revision),
    NotMember(Revision),
    FloorAhead,
    Unavailable,
    Failed,
    Refused,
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
            Self::Member(_)
            | Self::NotMember(_)
            | Self::FloorAhead
            | Self::Unavailable
            | Self::Failed => Self::Unavailable,
        }
    }
}

impl From<&CheckError> for Answer {
    fn from(error: &CheckError) -> Self {
        if error.reasons == [Reason::TokenAhead] {
            Self::FloorAhead
        } else if error.retry() {
            Self::Unavailable
        } else {
            Self::Failed
        }
    }
}
