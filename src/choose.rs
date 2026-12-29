use std::{
    error::Error,
    fmt,
    future::Future,
    sync::{Mutex, MutexGuard, PoisonError},
    time::Duration,
};

use crate::{ReadError, Revision};

pub trait LatestReader {
    fn latest(&self) -> impl Future<Output = Result<Revision, ReadError>> + Send;
}

pub trait Timer {
    fn elapsed_including_sleep(&self) -> Duration;
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum NoRevision {
    FloorAhead,
    LatestUnread(ReadError),
}

impl NoRevision {
    #[must_use]
    pub fn retry(&self) -> bool {
        match self {
            Self::FloorAhead | Self::LatestUnread(ReadError::Failed(_)) => true,
            Self::LatestUnread(ReadError::BadData(_)) => false,
        }
    }
}

impl fmt::Display for NoRevision {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::FloorAhead => write!(f, "the floor is ahead of the latest revision"),
            Self::LatestUnread(error) => write!(f, "the latest revision: {error}"),
        }
    }
}

impl Error for NoRevision {}

#[derive(Clone, Copy)]
struct Memory {
    newest: Revision,
    asked: Option<Duration>,
}

pub struct RevisionChooser<L, T> {
    store: L,
    timer: T,
    max_age: Duration,
    memory: Mutex<Memory>,
}

impl<L: LatestReader + Sync, T: Timer + Sync> RevisionChooser<L, T> {
    pub fn new(store: L, timer: T, max_age: Duration) -> Self {
        Self {
            store,
            timer,
            max_age,
            memory: Mutex::new(Memory {
                newest: Revision(0),
                asked: None,
            }),
        }
    }

    pub fn hear(&self, reported: Revision) {
        let mut memory = self.memory();
        memory.newest = memory.newest.max(reported);
    }

    pub async fn choose(&self, floor: Option<Revision>) -> Result<Revision, NoRevision> {
        let now = self.timer.elapsed_including_sleep();
        if let Some(known) = self.without_asking(now, floor) {
            return Ok(known);
        }
        let latest = self
            .store
            .latest()
            .await
            .map_err(NoRevision::LatestUnread)?;
        let newest = self.answered(now, latest);
        if floor.is_some_and(|floor| newest < floor) {
            return Err(NoRevision::FloorAhead);
        }
        Ok(newest)
    }

    fn without_asking(&self, now: Duration, floor: Option<Revision>) -> Option<Revision> {
        let Memory { newest, asked } = *self.memory();
        let (Some(floor), Some(asked)) = (floor, asked) else {
            return None;
        };
        let age = now.saturating_sub(asked);
        if floor <= newest && age <= self.max_age {
            Some(newest)
        } else {
            None
        }
    }

    fn answered(&self, asked: Duration, latest: Revision) -> Revision {
        let mut memory = self.memory();
        memory.newest = memory.newest.max(latest);
        memory.asked = Some(memory.asked.map_or(asked, |last| last.max(asked)));
        memory.newest
    }

    fn memory(&self) -> MutexGuard<'_, Memory> {
        self.memory.lock().unwrap_or_else(PoisonError::into_inner)
    }
}
