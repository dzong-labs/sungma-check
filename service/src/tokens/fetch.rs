use std::{error::Error, fmt, future::Future};

use jsonwebtoken::jwk::JwkSet;
use reqwest::{Client, Url, redirect};
use serde::{Deserialize, de::DeserializeOwned};

use super::Settings;

const LARGEST_RESPONSE: usize = 256 * 1024;
const MOST_REDIRECTS: usize = 5;

pub trait KeyFetcher {
    fn fetch(&self) -> impl Future<Output = Result<JwkSet, FetchError>> + Send;
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FetchError {
    Client,
    Unreachable,
    TimedOut,
    Redirect,
    Status(u16),
    TooLarge,
    Unreadable,
    OtherIssuer,
    KeysAddress,
    Insecure,
    NoKeys,
    Unfinished,
}

impl fmt::Display for FetchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let text = match self {
            Self::Client => "the HTTP client could not be built",
            Self::Unreachable => "the issuer could not be reached",
            Self::TimedOut => "the issuer did not answer in time",
            Self::Redirect => "the issuer redirected too often or to another origin",
            Self::Status(status) => return write!(f, "the issuer answered with status {status}"),
            Self::TooLarge => "the issuer's response is too large",
            Self::Unreadable => "the issuer's response could not be read",
            Self::OtherIssuer => "the discovery document names another issuer",
            Self::KeysAddress => "the address of the keys is not valid for the issuer",
            Self::Insecure => "the address is not https",
            Self::NoKeys => "the issuer gave no key that can be used",
            Self::Unfinished => "the fetch of the keys did not finish",
        };
        f.write_str(text)
    }
}

impl Error for FetchError {}

impl From<reqwest::Error> for FetchError {
    fn from(error: reqwest::Error) -> Self {
        if error.is_timeout() {
            Self::TimedOut
        } else if error.is_redirect() {
            Self::Redirect
        } else {
            Self::Unreachable
        }
    }
}

#[derive(Deserialize)]
struct Discovery {
    issuer: String,
    jwks_uri: String,
}

#[derive(Clone, Debug)]
pub struct HttpFetcher {
    client: Client,
    issuer: String,
    jwks_url: Option<Url>,
}

impl HttpFetcher {
    pub fn new(settings: &Settings) -> Result<Self, FetchError> {
        let same_origin = redirect::Policy::custom(|attempt| {
            let first = attempt.previous().first().map(Url::origin);
            if attempt.previous().len() <= MOST_REDIRECTS && first == Some(attempt.url().origin()) {
                attempt.follow()
            } else {
                attempt.error(FetchError::Redirect)
            }
        });
        let client = Client::builder()
            .timeout(settings.jwks_timeout)
            .redirect(same_origin)
            .build()
            .map_err(|_| FetchError::Client)?;
        Ok(Self {
            client,
            issuer: settings.issuer.clone(),
            jwks_url: settings.jwks_url.clone(),
        })
    }

    async fn discover(&self) -> Result<Url, FetchError> {
        let address = format!(
            "{}/.well-known/openid-configuration",
            self.issuer.trim_end_matches('/')
        );
        let address = Url::parse(&address).map_err(|_| FetchError::KeysAddress)?;
        let scheme = address.scheme().to_owned();
        let discovery: Discovery = self.read(address).await?;
        if discovery.issuer != self.issuer {
            return Err(FetchError::OtherIssuer);
        }
        Url::parse(&discovery.jwks_uri)
            .ok()
            .filter(|keys| keys.scheme() == scheme)
            .ok_or(FetchError::KeysAddress)
    }

    async fn read<T: DeserializeOwned>(&self, address: Url) -> Result<T, FetchError> {
        if !is_secure(&address) {
            return Err(FetchError::Insecure);
        }
        let mut response = self.client.get(address).send().await?;
        if !response.status().is_success() {
            return Err(FetchError::Status(response.status().as_u16()));
        }
        let mut body = Vec::new();
        while let Some(chunk) = response.chunk().await? {
            if body.len() + chunk.len() > LARGEST_RESPONSE {
                return Err(FetchError::TooLarge);
            }
            body.extend_from_slice(&chunk);
        }
        serde_json::from_slice(&body).map_err(|_| FetchError::Unreadable)
    }
}

pub(crate) fn is_secure(address: &Url) -> bool {
    match address.scheme() {
        "https" => true,
        "http" => matches!(
            address.host_str(),
            Some("localhost" | "127.0.0.1" | "[::1]")
        ),
        _ => false,
    }
}

impl KeyFetcher for HttpFetcher {
    async fn fetch(&self) -> Result<JwkSet, FetchError> {
        let address = match &self.jwks_url {
            Some(address) => address.clone(),
            None => self.discover().await?,
        };
        self.read(address).await
    }
}
