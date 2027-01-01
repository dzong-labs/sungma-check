use std::{error::Error, fmt};

use crate::{NamedSubject, NamedSubjectset, Reason, Revision, Verdict, reason::write_no_verdict};

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Question {
    pub set: NamedSubjectset,
    pub subject: NamedSubject,
    pub floor: Option<Revision>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Decision {
    pub revision: Revision,
    pub verdict: Verdict,
    pub reason: Option<Reason>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CheckError {
    pub revision: Option<Revision>,
    pub reasons: Vec<Reason>,
}

impl CheckError {
    #[must_use]
    pub fn retry(&self) -> bool {
        self.reasons
            .iter()
            .any(|reason| matches!(reason, Reason::FailedRead | Reason::TokenAhead))
    }
}

impl fmt::Display for CheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_no_verdict(f, &self.reasons)
    }
}

impl Error for CheckError {}
