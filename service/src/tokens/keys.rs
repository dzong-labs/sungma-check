use std::{
    collections::HashMap,
    sync::{Arc, Mutex, MutexGuard, PoisonError},
    time::Duration,
};

use jsonwebtoken::{
    DecodingKey,
    jwk::{Jwk, JwkSet, PublicKeyUse},
};
use time::OffsetDateTime;
use tokio::sync::OwnedMutexGuard;

use super::{FetchError, KeyFetcher, Settings};
use crate::{Clock, log};

pub(super) enum NoKey {
    Unknown,
    CannotTell(FetchError),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KeyState {
    Fresh,
    Failing(FetchError),
    Unusable(Option<FetchError>),
}

pub(super) struct Key {
    pub(super) jwk: Jwk,
    pub(super) decoding: Option<DecodingKey>,
}

#[derive(Default)]
struct Held {
    keys: HashMap<String, Arc<Key>>,
    fetched_at: Option<OffsetDateTime>,
    failure: Option<(OffsetDateTime, FetchError)>,
}

fn age(now: OffsetDateTime, then: OffsetDateTime) -> Duration {
    Duration::try_from(now - then).unwrap_or(Duration::MAX)
}

impl Held {
    fn fresh(&self, now: OffsetDateTime, max_age: Duration) -> bool {
        self.fetched_at.is_some_and(|at| age(now, at) < max_age)
    }

    fn may_fetch(&self, now: OffsetDateTime, renew_at: Duration, settings: &Settings) -> bool {
        match self.failure {
            Some((at, _)) => age(now, at) >= settings.jwks_retry,
            None => !self.fresh(now, renew_at),
        }
    }

    fn state(&self, now: OffsetDateTime, settings: &Settings) -> KeyState {
        let failed = self.failure.map(|(_, error)| error);
        if self.fresh(now, settings.jwks_max_age) {
            failed.map_or(KeyState::Fresh, KeyState::Failing)
        } else {
            KeyState::Unusable(failed)
        }
    }

    fn key(
        &self,
        kid: &str,
        rejected: Option<&Jwk>,
        now: OffsetDateTime,
        settings: &Settings,
    ) -> Result<Arc<Key>, NoKey> {
        let failed = self.failure.map(|(_, error)| error);
        if !self.fresh(now, settings.jwks_max_age) {
            return Err(NoKey::CannotTell(failed.unwrap_or(FetchError::Unfinished)));
        }
        match self.keys.get(kid).filter(|key| rejected != Some(&key.jwk)) {
            Some(key) => Ok(Arc::clone(key)),
            None => Err(failed.map_or(NoKey::Unknown, NoKey::CannotTell)),
        }
    }

    fn keep(
        &mut self,
        started: OffsetDateTime,
        ended: OffsetDateTime,
        fetched: Result<JwkSet, FetchError>,
    ) -> Result<(), FetchError> {
        match fetched.and_then(usable) {
            Ok(keys) => {
                self.keys = keys;
                self.fetched_at = Some(started);
                self.failure = None;
                Ok(())
            }
            Err(error) => {
                self.failure = Some((ended, error));
                Err(error)
            }
        }
    }
}

fn usable(set: JwkSet) -> Result<HashMap<String, Arc<Key>>, FetchError> {
    let keys: HashMap<_, _> = set
        .keys
        .into_iter()
        .filter(|jwk| {
            matches!(
                jwk.common.public_key_use,
                None | Some(PublicKeyUse::Signature)
            )
        })
        .filter_map(|jwk| {
            let kid = jwk.common.key_id.clone()?;
            let decoding = DecodingKey::from_jwk(&jwk).ok();
            Some((kid, Arc::new(Key { jwk, decoding })))
        })
        .collect();
    if keys.is_empty() {
        return Err(FetchError::NoKeys);
    }
    Ok(keys)
}

fn lock(held: &Mutex<Held>) -> MutexGuard<'_, Held> {
    held.lock().unwrap_or_else(PoisonError::into_inner)
}

pub(super) struct Keys<F, C> {
    fetcher: Arc<F>,
    clock: Arc<C>,
    held: Arc<Mutex<Held>>,
    fetching: Arc<tokio::sync::Mutex<()>>,
}

impl<F, C> Keys<F, C>
where
    F: KeyFetcher + Send + Sync + 'static,
    C: Clock + Send + Sync + 'static,
{
    pub(super) fn new(fetcher: F, clock: C) -> Self {
        Self {
            fetcher: Arc::new(fetcher),
            clock: Arc::new(clock),
            held: Arc::default(),
            fetching: Arc::default(),
        }
    }

    pub(super) fn now(&self) -> OffsetDateTime {
        self.clock.now()
    }

    pub(super) async fn find(
        &self,
        kid: &str,
        rejected: Option<&Jwk>,
        settings: &Settings,
    ) -> Result<Arc<Key>, NoKey> {
        if let Ok(key) = lock(&self.held).key(kid, rejected, self.now(), settings) {
            return Ok(key);
        }
        let turn = Arc::clone(&self.fetching).lock_owned().await;
        let now = self.now();
        let renew_at = settings.jwks_refetch.min(settings.jwks_max_age);
        {
            let held = lock(&self.held);
            let found = held.key(kid, rejected, now, settings);
            if found.is_ok() || !held.may_fetch(now, renew_at, settings) {
                return found;
            }
        }
        let _ = self.fetch(now, turn).await;
        lock(&self.held).key(kid, rejected, self.now(), settings)
    }

    pub(super) async fn refresh_due(&self, settings: &Settings) -> Result<(), FetchError> {
        let renew_at = settings.jwks_max_age - settings.jwks_max_age / 4;
        let turn = Arc::clone(&self.fetching).lock_owned().await;
        let now = self.now();
        if !lock(&self.held).may_fetch(now, renew_at, settings) {
            return Ok(());
        }
        self.fetch(now, turn).await
    }

    pub(super) fn state(&self, settings: &Settings) -> KeyState {
        lock(&self.held).state(self.now(), settings)
    }

    async fn fetch(
        &self,
        started: OffsetDateTime,
        turn: OwnedMutexGuard<()>,
    ) -> Result<(), FetchError> {
        let fetcher = Arc::clone(&self.fetcher);
        let clock = Arc::clone(&self.clock);
        let held = Arc::clone(&self.held);
        let kept = tokio::spawn(async move {
            let fetched = tokio::spawn(async move { fetcher.fetch().await })
                .await
                .unwrap_or(Err(FetchError::Unfinished));
            let had_failed = lock(&held).failure.is_some();
            let kept = lock(&held).keep(started, clock.now(), fetched);
            match kept {
                Err(error) => log::fetch_failed(&error),
                Ok(()) if had_failed => log::fetch_works_again(),
                Ok(()) => {}
            }
            drop(turn);
            kept
        });
        kept.await.unwrap_or(Err(FetchError::Unfinished))
    }
}
