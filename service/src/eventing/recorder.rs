use std::{
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
    time::Duration,
};

use tokio::time::timeout;

use super::{
    Envelope, Event, EventStore, Origin, Payload, ReachableStore, Source, TraceId, Unrecorded,
};
use crate::Clock;

pub trait UniqueIds {
    fn next(&self) -> String;
}

pub struct Recorder<E, C, I> {
    store: E,
    clock: C,
    ids: I,
    source: Arc<Source>,
    wait: Duration,
    next: AtomicU64,
}

impl<E, C: Clock, I: UniqueIds> Recorder<E, C, I> {
    pub fn new(store: E, clock: C, ids: I, origin: Origin, wait: Duration) -> Self {
        let run = ids.next();
        Self {
            store,
            clock,
            ids,
            source: Arc::new(Source { origin, run }),
            wait,
            next: AtomicU64::new(1),
        }
    }

    pub async fn record<P: Payload>(&self, trace_id: TraceId, data: P) -> Result<(), Unrecorded>
    where
        E: EventStore<P>,
    {
        let event = Event {
            envelope: self.envelope::<P>(trace_id),
            data,
        };
        timeout(self.wait, self.store.record(&event))
            .await
            .unwrap_or_else(|_| Err(Unrecorded("the wait for it passed".into())))
    }

    fn envelope<P: Payload>(&self, trace_id: TraceId) -> Envelope {
        Envelope {
            id: self.ids.next(),
            event_type: P::TYPE,
            schema_version: P::SCHEMA_VERSION,
            source: Arc::clone(&self.source),
            sequence: self.next.fetch_add(1, Ordering::Relaxed),
            recorded_at: self.clock.now(),
            trace_id,
        }
    }
}

impl<E, C, I> ReachableStore for Recorder<E, C, I>
where
    E: ReachableStore + Sync,
    C: Sync,
    I: Sync,
{
    async fn reach(&self) -> Result<(), Unrecorded> {
        self.store.reach().await
    }
}
