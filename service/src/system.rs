use std::{env, fs, process};

use time::OffsetDateTime;

use crate::{
    Clock,
    eventing::{Origin, RandomTraceIds, TraceIds, UniqueIds},
    origin,
};

#[derive(Clone, Copy)]
pub(crate) struct SystemClock;

impl Clock for SystemClock {
    fn now(&self) -> OffsetDateTime {
        OffsetDateTime::now_utc()
    }
}

#[derive(Clone, Copy)]
pub(crate) struct RandomIds;

impl UniqueIds for RandomIds {
    fn next(&self) -> String {
        RandomTraceIds.next().to_string()
    }
}

pub(crate) fn this_process() -> Origin {
    let node = fs::read_to_string("/proc/sys/kernel/hostname")
        .ok()
        .or_else(|| env::var("COMPUTERNAME").ok())
        .map_or_else(|| "unknown".into(), |name| name.trim().to_owned());
    origin(node, process::id().to_string())
}
