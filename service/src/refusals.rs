use std::{
    collections::BTreeMap,
    convert::Infallible,
    future::Future,
    net::IpAddr,
    sync::{Arc, Mutex, MutexGuard, PoisonError},
    time::Duration,
};

use time::OffsetDateTime;
use tokio::{
    sync::{Mutex as Turn, Semaphore},
    task::JoinSet,
    time::sleep,
};

use crate::{
    ClientId, Clock, RateLimited, RefusedCounts, Unauthenticated, UnauthenticatedRequest,
    eventing::{EventStore, Payload, Recorder, TraceId, TraceIds, UniqueIds, Unrecorded},
    log,
    settings::Refused,
};

const ROOM: usize = 16;

pub(crate) trait TurnedAway {
    fn over_limit(&self, client: &ClientId);

    fn unauthenticated(
        &self,
        trace_id: TraceId,
        request: UnauthenticatedRequest,
    ) -> impl Future<Output = ()> + Send;
}

#[derive(Default)]
struct Counts {
    clients: BTreeMap<String, u64>,
    addresses: BTreeMap<IpAddr, BTreeMap<&'static str, u64>>,
    rest: BTreeMap<&'static str, u64>,
}

impl Counts {
    fn is_empty(&self) -> bool {
        self.clients.is_empty() && self.addresses.is_empty() && self.rest.is_empty()
    }

    fn client(&mut self, client: String, count: u64) {
        *self.clients.entry(client).or_default() += count;
    }

    fn unauthenticated(
        &mut self,
        cause: &'static str,
        address: Option<IpAddr>,
        count: u64,
        most: usize,
    ) {
        let room = self.addresses.len() < most;
        let causes = match address {
            Some(address) if room || self.addresses.contains_key(&address) => {
                self.addresses.entry(address).or_default()
            }
            _ => &mut self.rest,
        };
        *causes.entry(cause).or_default() += count;
    }

    fn add(&mut self, other: Self, most: usize) {
        for (client, count) in other.clients {
            self.client(client, count);
        }
        for (address, causes) in other.addresses {
            for (cause, count) in causes {
                self.unauthenticated(cause, Some(address), count, most);
            }
        }
        for (cause, count) in other.rest {
            self.unauthenticated(cause, None, count, most);
        }
    }

    fn told(&self, from: OffsetDateTime, to: OffsetDateTime) -> RefusedCounts {
        let rate_limited = self
            .clients
            .iter()
            .map(|(client, count)| RateLimited {
                client_id: client.clone(),
                count: *count,
            })
            .collect();
        let by_address = self
            .addresses
            .iter()
            .flat_map(|(address, causes)| causes.iter().map(move |held| (Some(*address), held)));
        let rest = self.rest.iter().map(|held| (None, held));
        let unauthenticated = by_address
            .chain(rest)
            .map(|(address, (cause, count))| Unauthenticated {
                cause,
                address,
                count: *count,
            })
            .collect();
        RefusedCounts {
            from,
            to,
            rate_limited,
            unauthenticated,
        }
    }
}

struct Tally {
    counts: Counts,
    since: OffsetDateTime,
    logged: Option<OffsetDateTime>,
    tried: u32,
}

struct Untold<'a> {
    tally: &'a Mutex<Tally>,
    from: OffsetDateTime,
    counts: Counts,
    most: usize,
}

impl Drop for Untold<'_> {
    fn drop(&mut self) {
        if !self.counts.is_empty() {
            let mut tally = held(self.tally);
            let newer = std::mem::replace(&mut tally.counts, std::mem::take(&mut self.counts));
            tally.counts.add(newer, self.most);
            tally.since = tally.since.min(self.from);
        }
    }
}

fn held(tally: &Mutex<Tally>) -> MutexGuard<'_, Tally> {
    tally.lock().unwrap_or_else(PoisonError::into_inner)
}

pub struct Refusals<E, C, I, T> {
    recorder: Arc<Recorder<E, C, I>>,
    clock: C,
    trace_ids: T,
    interval: Duration,
    most: usize,
    most_events: u32,
    room: Semaphore,
    telling: Turn<()>,
    tally: Mutex<Tally>,
}

impl<E, C, I, T> Refusals<E, C, I, T>
where
    E: EventStore<UnauthenticatedRequest> + EventStore<RefusedCounts> + Send + Sync + 'static,
    C: Clock + Send + Sync + 'static,
    I: UniqueIds + Send + Sync + 'static,
    T: TraceIds + Send + Sync + 'static,
{
    pub fn new(recorder: Recorder<E, C, I>, clock: C, trace_ids: T, settings: Refused) -> Self {
        let tally = Tally {
            counts: Counts::default(),
            since: clock.now(),
            logged: None,
            tried: 0,
        };
        Self {
            recorder: Arc::new(recorder),
            clock,
            trace_ids,
            interval: settings.count_interval,
            most: usize::try_from(settings.addresses.get()).unwrap_or(usize::MAX),
            most_events: settings.events.get(),
            room: Semaphore::new(ROOM),
            telling: Turn::new(()),
            tally: Mutex::new(tally),
        }
    }

    pub async fn keep_counting(&self) -> Infallible {
        loop {
            sleep(self.interval).await;
            self.record_counts().await;
        }
    }

    pub async fn record_counts(&self) {
        let _turn = self.telling.lock().await;
        let mut untold = self.take();
        if untold.counts.is_empty() {
            return;
        }
        let data = untold.counts.told(untold.from, self.clock.now());
        let trace_id = self.trace_ids.next();
        match self.record(trace_id, data).await {
            Ok(()) => untold.counts = Counts::default(),
            Err(error) => log::counts_unrecorded(trace_id, &error.0),
        }
    }

    async fn record<P>(&self, trace_id: TraceId, data: P) -> Result<(), Unrecorded>
    where
        P: Payload + Send + Sync + 'static,
        E: EventStore<P>,
    {
        let recorder = Arc::clone(&self.recorder);
        let mut recording = JoinSet::new();
        recording.spawn(async move { recorder.record(trace_id, data).await });
        match recording.join_next().await {
            Some(Ok(recorded)) => recorded,
            _ => Err(Unrecorded("its task panicked".into())),
        }
    }

    fn take(&self) -> Untold<'_> {
        let mut tally = held(&self.tally);
        let from = tally.since;
        tally.since = self.clock.now();
        tally.tried = 0;
        Untold {
            tally: &self.tally,
            from,
            counts: std::mem::take(&mut tally.counts),
            most: self.most,
        }
    }

    fn count(&self, cause: &'static str, address: Option<IpAddr>) {
        held(&self.tally)
            .counts
            .unauthenticated(cause, address, 1, self.most);
    }

    fn may_try(&self) -> bool {
        let mut tally = held(&self.tally);
        let free = tally.tried < self.most_events;
        tally.tried += u32::from(free);
        free
    }

    fn may_log(&self) -> bool {
        let mut tally = held(&self.tally);
        let now = self.clock.now();
        let due = tally
            .logged
            .is_none_or(|last| now < last || now - last >= self.interval);
        if due {
            tally.logged = Some(now);
        }
        due
    }
}

impl<E, C, I, T> TurnedAway for Refusals<E, C, I, T>
where
    E: EventStore<UnauthenticatedRequest> + EventStore<RefusedCounts> + Send + Sync + 'static,
    C: Clock + Send + Sync + 'static,
    I: UniqueIds + Send + Sync + 'static,
    T: TraceIds + Send + Sync + 'static,
{
    fn over_limit(&self, client: &ClientId) {
        held(&self.tally).counts.client(client.0.clone(), 1);
    }

    async fn unauthenticated(&self, trace_id: TraceId, request: UnauthenticatedRequest) {
        let (cause, address) = (request.cause, request.request.address);
        let room = self.room.try_acquire().ok();
        let Some(_room) = room.filter(|_| self.may_try()) else {
            self.count(cause, address);
            return;
        };
        let id = request.request.id.clone();
        if let Err(error) = self.record(trace_id, request).await {
            self.count(cause, address);
            if self.may_log() {
                log::failed(&id, trace_id, "event", &error.0);
            }
        }
    }
}
