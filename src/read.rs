use std::{error::Error, fmt};

/// A position on the revision clock. Writes that overlap may share one.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Revision(pub u64);

/// Why a read gave no answer. Only a failed read is worth retrying (G14).
/// The text is for whoever operates Check.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ReadError {
    /// The read didn't finish.
    Failed(String),
    /// A stored item can't be read as what it should be.
    BadData(String),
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
