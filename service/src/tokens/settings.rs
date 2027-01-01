use std::time::Duration;

use reqwest::Url;
use serde::Deserialize;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Deserialize)]
pub enum Algorithm {
    RS256,
    RS384,
    RS512,
    PS256,
    PS384,
    PS512,
    ES256,
    ES384,
    EdDSA,
}

impl Algorithm {
    pub(crate) fn header(self) -> jsonwebtoken::Algorithm {
        use jsonwebtoken::Algorithm as Header;
        match self {
            Self::RS256 => Header::RS256,
            Self::RS384 => Header::RS384,
            Self::RS512 => Header::RS512,
            Self::PS256 => Header::PS256,
            Self::PS384 => Header::PS384,
            Self::PS512 => Header::PS512,
            Self::ES256 => Header::ES256,
            Self::ES384 => Header::ES384,
            Self::EdDSA => Header::EdDSA,
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Settings {
    pub issuer: String,
    pub audience: String,
    pub jwks_url: Option<Url>,
    pub algorithms: Vec<Algorithm>,
    pub clock_skew: Duration,
    pub jwks_max_age: Duration,
    pub jwks_refetch: Duration,
    pub jwks_retry: Duration,
    pub jwks_timeout: Duration,
}

impl Settings {
    #[must_use]
    pub fn new(issuer: String, audience: String) -> Self {
        Self {
            issuer,
            audience,
            jwks_url: None,
            algorithms: vec![Algorithm::ES256],
            clock_skew: Duration::from_secs(300),
            jwks_max_age: Duration::from_secs(3600),
            jwks_refetch: Duration::from_secs(30),
            jwks_retry: Duration::from_secs(10),
            jwks_timeout: Duration::from_secs(10),
        }
    }
}
