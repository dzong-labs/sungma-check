use std::{
    collections::HashMap,
    sync::{Mutex, MutexGuard, PoisonError},
    time::Duration,
};

use time::OffsetDateTime;

use crate::{ClientId, Clock, settings::RateLimit};

const FEWEST_SWEPT: usize = 1024;
const SECOND: Duration = Duration::from_secs(1);

struct Counted {
    next: HashMap<ClientId, OffsetDateTime>,
    sweep_past: usize,
}

impl Counted {
    fn sweep(&mut self, now: OffsetDateTime) {
        if self.next.len() > self.sweep_past {
            self.next.retain(|_, next| *next > now);
            self.next.shrink_to_fit();
            self.sweep_past = FEWEST_SWEPT.max(self.next.len() * 2);
        }
    }
}

pub struct Limiter<C> {
    limit: RateLimit,
    clock: C,
    counted: Mutex<Counted>,
}

impl<C: Clock> Limiter<C> {
    pub fn new(limit: RateLimit, clock: C) -> Self {
        let counted = Counted {
            next: HashMap::new(),
            sweep_past: FEWEST_SWEPT,
        };
        Self {
            limit,
            clock,
            counted: Mutex::new(counted),
        }
    }

    #[must_use]
    pub fn take(&self, client: &ClientId) -> bool {
        let rate = self
            .limit
            .clients
            .get(client)
            .unwrap_or(&self.limit.requests_per_second)
            .get();
        let interval = SECOND / rate;
        let window = interval * rate;
        let mut counted = self.counted();
        let now = self.clock.now();
        let next = counted
            .next
            .get(client)
            .copied()
            .filter(|next| *next - now <= window)
            .map_or(now, |next| next.max(now));
        if next - now > window - interval {
            return false;
        }
        counted.next.insert(client.clone(), next + interval);
        counted.sweep(now);
        true
    }

    #[must_use]
    pub fn tracked(&self) -> usize {
        self.counted().next.len()
    }

    fn counted(&self) -> MutexGuard<'_, Counted> {
        self.counted.lock().unwrap_or_else(PoisonError::into_inner)
    }
}
