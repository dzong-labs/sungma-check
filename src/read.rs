use std::{error::Error, fmt};

use crate::Reason;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Revision(pub u64);

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ReadError {
    Failed(String),
    BadData(String),
}

impl ReadError {
    pub(crate) fn retry(&self) -> bool {
        match self {
            Self::Failed(_) => true,
            Self::BadData(_) => false,
        }
    }

    pub(crate) fn reason(&self) -> Reason {
        match self {
            Self::Failed(_) => Reason::FailedRead,
            Self::BadData(_) => Reason::BadData,
        }
    }
}

impl fmt::Display for ReadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Failed(why) => write!(f, "failed read: {why}"),
            Self::BadData(why) => write!(f, "bad data: {why}"),
        }
    }
}

impl Error for ReadError {}
