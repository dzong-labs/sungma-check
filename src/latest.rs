use std::{error::Error, fmt, future::Future};

use crate::{ReadError, Revision};

pub trait LatestReader {
    fn latest(&self) -> impl Future<Output = Result<Revision, ReadError>> + Send;
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum NoRevision {
    FloorAhead { latest: Revision },
    LatestUnread(ReadError),
}

impl NoRevision {
    #[must_use]
    pub fn retry(&self) -> bool {
        match self {
            Self::FloorAhead { .. } | Self::LatestUnread(ReadError::Failed(_)) => true,
            Self::LatestUnread(ReadError::BadData(_)) => false,
        }
    }
}

impl fmt::Display for NoRevision {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::FloorAhead { .. } => write!(f, "the floor is ahead of the latest revision"),
            Self::LatestUnread(error) => write!(f, "the latest revision: {error}"),
        }
    }
}

impl Error for NoRevision {}

pub async fn latest_revision<L: LatestReader + Sync>(
    store: &L,
    floor: Option<Revision>,
) -> Result<Revision, NoRevision> {
    let latest = store.latest().await.map_err(NoRevision::LatestUnread)?;
    if floor.is_some_and(|floor| latest < floor) {
        return Err(NoRevision::FloorAhead { latest });
    }
    Ok(latest)
}
