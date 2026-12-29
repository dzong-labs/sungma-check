use std::{error::Error, fmt, future::Future};

use crate::{ReadError, Revision};

pub trait HeadReader {
    fn head(&self) -> impl Future<Output = Result<Revision, ReadError>> + Send;
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum NoRevision {
    FloorAhead { head: Revision },
    HeadUnread(ReadError),
}

impl NoRevision {
    #[must_use]
    pub fn retry(&self) -> bool {
        match self {
            Self::FloorAhead { .. } => true,
            Self::HeadUnread(error) => error.retry(),
        }
    }
}

impl fmt::Display for NoRevision {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::FloorAhead { .. } => write!(f, "the floor is ahead of the head revision"),
            Self::HeadUnread(error) => write!(f, "the head revision: {error}"),
        }
    }
}

impl Error for NoRevision {}

pub async fn head_revision<H: HeadReader + Sync>(
    store: &H,
    floor: Option<Revision>,
) -> Result<Revision, NoRevision> {
    choose(store.head().await, floor)
}

pub(crate) fn choose(
    head: Result<Revision, ReadError>,
    floor: Option<Revision>,
) -> Result<Revision, NoRevision> {
    let head = head.map_err(NoRevision::HeadUnread)?;
    if floor.is_some_and(|floor| head < floor) {
        return Err(NoRevision::FloorAhead { head });
    }
    Ok(head)
}
