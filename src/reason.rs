use std::fmt;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Reason {
    FailedRead,
    BadData,
    TokenAhead,
    Limit,
    Contradictory,
    NotDefined,
}

impl fmt::Display for Reason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::FailedRead => "a read failed",
            Self::BadData => "a read gave bad data",
            Self::TokenAhead => "the floor is ahead of the head revision",
            Self::Limit => "the depth limit was passed",
            Self::Contradictory => "the membership is contradictory",
            Self::NotDefined => "a name has no record",
        })
    }
}

pub(crate) fn write_no_verdict(f: &mut fmt::Formatter<'_>, reasons: &[Reason]) -> fmt::Result {
    let reasons: Vec<_> = reasons.iter().map(Reason::to_string).collect();
    write!(f, "no verdict: {}", reasons.join(", "))
}
