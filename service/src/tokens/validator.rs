use std::{convert::Infallible, error::Error, fmt};

use jsonwebtoken::Header;
use serde_json::{Map, Value};
use sungma_check::Identity;
use time::OffsetDateTime;
use tokio::time::sleep;

use super::{
    FetchError, KeyFetcher, Settings, jwt,
    keys::{KeyState, Keys, NoKey},
};
use crate::{ClientId, Clock};

pub(crate) const LONGEST_ID: usize = 255;

#[derive(Clone, PartialEq, Eq)]
pub struct Claims {
    pub identity: Identity,
    pub client_id: ClientId,
}

impl fmt::Debug for Claims {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Claims").finish_non_exhaustive()
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cause {
    Missing,
    Malformed,
    BadlySigned,
    Expired,
    NotYetValid,
    ForAnotherService,
    WithoutSubject,
    WithoutClientId,
    PastLimit,
}

impl Cause {
    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::Missing => "missing",
            Self::Malformed => "malformed",
            Self::BadlySigned => "badly_signed",
            Self::Expired => "expired",
            Self::NotYetValid => "not_yet_valid",
            Self::ForAnotherService => "for_another_service",
            Self::WithoutSubject => "without_sub",
            Self::WithoutClientId => "without_client_id",
            Self::PastLimit => "past_limit",
        }
    }
}

impl fmt::Display for Cause {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Missing => "there is no token",
            Self::Malformed => "the token is malformed",
            Self::BadlySigned => "the token is badly signed",
            Self::Expired => "the token has expired",
            Self::NotYetValid => "the token is not valid yet",
            Self::ForAnotherService => "the token is meant for another service",
            Self::WithoutSubject => "the token has no sub",
            Self::WithoutClientId => "the token has no client id",
            Self::PastLimit => "the token's sub or client id is past its limit",
        })
    }
}

#[derive(Clone, PartialEq, Eq)]
pub enum TokenError {
    Invalid {
        cause: Cause,
        identity: Option<Identity>,
    },
    CannotTell(FetchError),
}

impl fmt::Debug for TokenError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Invalid { cause, .. } => f
                .debug_struct("Invalid")
                .field("cause", cause)
                .finish_non_exhaustive(),
            Self::CannotTell(error) => f.debug_tuple("CannotTell").field(error).finish(),
        }
    }
}

impl TokenError {
    pub(crate) fn cause_and_identity(&self) -> (&'static str, Option<&Identity>) {
        match self {
            Self::Invalid { cause, identity } => (cause.name(), identity.as_ref()),
            Self::CannotTell(_) => ("unchecked", None),
        }
    }
}

impl fmt::Display for TokenError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Invalid { cause, .. } => cause.fmt(f),
            Self::CannotTell(error) => write!(f, "the token can't be checked: {error}"),
        }
    }
}

impl Error for TokenError {}

impl From<Cause> for TokenError {
    fn from(cause: Cause) -> Self {
        Self::Invalid {
            cause,
            identity: None,
        }
    }
}

impl From<NoKey> for TokenError {
    fn from(none: NoKey) -> Self {
        match none {
            NoKey::Unknown => Cause::BadlySigned.into(),
            NoKey::CannotTell(error) => Self::CannotTell(error),
        }
    }
}

pub struct Validator<F, C> {
    settings: Settings,
    keys: Keys<F, C>,
}

impl<F, C> Validator<F, C>
where
    F: KeyFetcher + Send + Sync + 'static,
    C: Clock + Send + Sync + 'static,
{
    pub fn new(settings: Settings, fetcher: F, clock: C) -> Self {
        Self {
            settings,
            keys: Keys::new(fetcher, clock),
        }
    }

    pub async fn validate(&self, token: &str) -> Result<Claims, TokenError> {
        let (header, payload) = self.verify(token).await?;
        let subject = id(&payload, "sub", Cause::WithoutSubject).map(Identity::new);
        let identity = subject.as_ref().ok().cloned();
        self.check(&header, &payload, subject)
            .map_err(|cause| TokenError::Invalid { cause, identity })
    }

    pub async fn refresh_due(&self) -> Result<(), FetchError> {
        self.keys.refresh_due(&self.settings).await
    }

    pub async fn keep_renewed(&self) -> Infallible {
        loop {
            let _ = self.refresh_due().await;
            sleep(self.settings.jwks_retry).await;
        }
    }

    #[must_use]
    pub fn key_state(&self) -> KeyState {
        self.keys.state(&self.settings)
    }

    async fn verify(&self, token: &str) -> Result<(Header, Map<String, Value>), TokenError> {
        let (header, payload) = jwt::parse(token).ok_or(Cause::Malformed)?;
        match payload.get("iss") {
            Some(Value::String(issuer)) if *issuer == self.settings.issuer => {}
            Some(Value::String(_)) => return Err(Cause::BadlySigned.into()),
            _ => return Err(Cause::Malformed.into()),
        }
        let algorithm = self
            .settings
            .algorithms
            .iter()
            .copied()
            .find(|allowed| allowed.header() == header.alg)
            .ok_or(Cause::BadlySigned)?;
        let kid = header.kid.as_deref().ok_or(Cause::BadlySigned)?;
        let key = self.keys.find(kid, None, &self.settings).await?;
        if !jwt::is_signed(token, &key, algorithm) {
            let newer = self.keys.find(kid, Some(&key.jwk), &self.settings).await;
            if !newer.is_ok_and(|key| jwt::is_signed(token, &key, algorithm)) {
                return Err(Cause::BadlySigned.into());
            }
        }
        Ok((header, payload))
    }

    fn check(
        &self,
        header: &Header,
        payload: &Map<String, Value>,
        subject: Result<Identity, Cause>,
    ) -> Result<Claims, Cause> {
        if !header.typ.as_deref().is_some_and(is_access_token) {
            return Err(Cause::Malformed);
        }
        if !names(payload.get("aud"), &self.settings.audience)? {
            return Err(Cause::ForAnotherService);
        }
        let now = (self.keys.now() - OffsetDateTime::UNIX_EPOCH).as_seconds_f64();
        let skew = self.settings.clock_skew.as_secs_f64();
        if now >= skew + time(payload, "exp")?.ok_or(Cause::Malformed)? {
            return Err(Cause::Expired);
        }
        if time(payload, "nbf")?.is_some_and(|from| now + skew < from) {
            return Err(Cause::NotYetValid);
        }
        let identity = subject?;
        let client_id = id(payload, "client_id", Cause::WithoutClientId)?;
        Ok(Claims {
            identity,
            client_id: ClientId(client_id.to_owned()),
        })
    }
}

fn is_access_token(token_type: &str) -> bool {
    ["at+jwt", "application/at+jwt"]
        .iter()
        .any(|accepted| token_type.eq_ignore_ascii_case(accepted))
}

fn id<'a>(payload: &'a Map<String, Value>, claim: &str, absent: Cause) -> Result<&'a str, Cause> {
    match payload.get(claim) {
        Some(Value::String(id)) if id.len() > LONGEST_ID => Err(Cause::PastLimit),
        Some(Value::String(id)) if !id.is_empty() => Ok(id),
        _ => Err(absent),
    }
}

fn names(audience: Option<&Value>, ours: &str) -> Result<bool, Cause> {
    match audience {
        None => Ok(false),
        Some(Value::String(one)) => Ok(one == ours),
        Some(Value::Array(many)) => many.iter().try_fold(false, |found, one| {
            let one = one.as_str().ok_or(Cause::Malformed)?;
            Ok(found || one == ours)
        }),
        Some(_) => Err(Cause::Malformed),
    }
}

fn time(payload: &Map<String, Value>, claim: &str) -> Result<Option<f64>, Cause> {
    payload
        .get(claim)
        .map(|at| at.as_f64().ok_or(Cause::Malformed))
        .transpose()
}
