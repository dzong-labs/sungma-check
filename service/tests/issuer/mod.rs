#![allow(dead_code)]

use std::{
    error::Error,
    sync::{
        Arc, LazyLock, Mutex, MutexGuard, PoisonError,
        atomic::{AtomicBool, AtomicUsize, Ordering},
    },
    time::Duration,
};

use aws_lc_rs::{
    rand::SystemRandom,
    rsa::{KeySize, PublicKeyComponents},
    signature::{
        self, ECDSA_P256_SHA256_FIXED_SIGNING, ECDSA_P384_SHA384_FIXED_SIGNING, EcdsaKeyPair,
        Ed25519KeyPair, KeyPair,
    },
};
use base64::{Engine, engine::general_purpose::URL_SAFE_NO_PAD};
use serde_json::{Value, json};
use sungma_check_service::{
    Clock,
    tokens::{Algorithm, Claims, FetchError, JwkSet, KeyFetcher, TokenError, Validator},
};
use time::OffsetDateTime;
use tokio::{
    sync::watch,
    task::{JoinSet, yield_now},
};

pub type TestResult<T = ()> = Result<T, Box<dyn Error + Send + Sync>>;

pub const NOW: u64 = 1_800_000_000;
pub const ISSUER: &str = "https://issuer.test";
pub const AUDIENCE: &str = "check";

pub fn encode(bytes: impl AsRef<[u8]>) -> String {
    URL_SAFE_NO_PAD.encode(bytes)
}

static RSA: LazyLock<Option<aws_lc_rs::rsa::KeyPair>> =
    LazyLock::new(|| aws_lc_rs::rsa::KeyPair::generate(KeySize::Rsa2048).ok());

fn held<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

enum Private {
    Ec(EcdsaKeyPair),
    Ed(Ed25519KeyPair),
    Rsa(
        &'static aws_lc_rs::rsa::KeyPair,
        &'static dyn signature::RsaEncoding,
    ),
}

pub struct Signer {
    pub algorithm: Algorithm,
    pub kid: String,
    private: Private,
}

impl Signer {
    pub fn new(kid: &str) -> TestResult<Self> {
        Self::of(Algorithm::ES256, kid)
    }

    pub fn of(algorithm: Algorithm, kid: &str) -> TestResult<Self> {
        let rsa = |padding| -> TestResult<Private> {
            let pair = RSA.as_ref().ok_or("no RSA key pair")?;
            Ok(Private::Rsa(pair, padding))
        };
        let private = match algorithm {
            Algorithm::ES256 => {
                Private::Ec(EcdsaKeyPair::generate(&ECDSA_P256_SHA256_FIXED_SIGNING)?)
            }
            Algorithm::ES384 => {
                Private::Ec(EcdsaKeyPair::generate(&ECDSA_P384_SHA384_FIXED_SIGNING)?)
            }
            Algorithm::EdDSA => Private::Ed(Ed25519KeyPair::generate()?),
            Algorithm::RS256 => rsa(&signature::RSA_PKCS1_SHA256)?,
            Algorithm::RS384 => rsa(&signature::RSA_PKCS1_SHA384)?,
            Algorithm::RS512 => rsa(&signature::RSA_PKCS1_SHA512)?,
            Algorithm::PS256 => rsa(&signature::RSA_PSS_SHA256)?,
            Algorithm::PS384 => rsa(&signature::RSA_PSS_SHA384)?,
            Algorithm::PS512 => rsa(&signature::RSA_PSS_SHA512)?,
        };
        Ok(Self {
            algorithm,
            kid: kid.into(),
            private,
        })
    }

    pub fn name(&self) -> String {
        format!("{:?}", self.algorithm)
    }

    pub fn jwk(&self) -> Value {
        let mut jwk = match &self.private {
            Private::Ec(pair) => {
                let point = pair.public_key().as_ref();
                let half = point.len() / 2;
                let curve = if self.algorithm == Algorithm::ES256 {
                    "P-256"
                } else {
                    "P-384"
                };
                let x: Vec<u8> = point.iter().copied().skip(1).take(half).collect();
                let y: Vec<u8> = point.iter().copied().skip(1 + half).collect();
                json!({ "kty": "EC", "crv": curve, "x": encode(x), "y": encode(y) })
            }
            Private::Ed(pair) => json!({
                "kty": "OKP",
                "crv": "Ed25519",
                "x": encode(pair.public_key().as_ref()),
            }),
            Private::Rsa(pair, _) => {
                let public = PublicKeyComponents::<Vec<u8>>::from(pair.public_key());
                json!({ "kty": "RSA", "n": encode(public.n), "e": encode(public.e) })
            }
        };
        if let Value::Object(members) = &mut jwk {
            members.insert("kid".into(), json!(self.kid));
        }
        jwk
    }

    pub fn header(&self) -> Value {
        json!({ "alg": self.name(), "typ": "at+jwt", "kid": self.kid })
    }

    pub fn token(&self, sub: &str) -> TestResult<String> {
        let client = format!("{sub}-client");
        self.sign(&with(claims(), json!({ "sub": sub, "client_id": client }))?)
    }

    pub fn sign(&self, claims: &Value) -> TestResult<String> {
        self.sign_parts(&self.header(), &claims.to_string())
    }

    pub fn sign_parts(&self, header: &Value, payload: &str) -> TestResult<String> {
        let message = format!("{}.{}", encode(header.to_string()), encode(payload));
        let random = SystemRandom::new();
        let signature = match &self.private {
            Private::Ec(pair) => pair.sign(&random, message.as_bytes())?.as_ref().to_vec(),
            Private::Ed(pair) => pair.sign(message.as_bytes()).as_ref().to_vec(),
            Private::Rsa(pair, padding) => {
                let mut signature = vec![0; pair.public_modulus_len()];
                pair.sign(*padding, &random, message.as_bytes(), &mut signature)?;
                signature
            }
        };
        Ok(format!("{message}.{}", encode(signature)))
    }
}

pub fn claims() -> Value {
    json!({
        "iss": ISSUER,
        "sub": "alice",
        "client_id": "billing-client",
        "aud": AUDIENCE,
        "exp": NOW + 600,
        "nbf": NOW - 10,
    })
}

pub fn with(mut value: Value, changes: Value) -> TestResult<Value> {
    let (Value::Object(members), Value::Object(changes)) = (&mut value, changes) else {
        return Err("expected JSON objects".into());
    };
    for (name, change) in changes {
        if change.is_null() {
            members.remove(&name);
        } else {
            members.insert(name, change);
        }
    }
    Ok(value)
}

#[derive(Clone, Default)]
pub struct ManualClock(Arc<Mutex<Duration>>);

impl ManualClock {
    pub fn advance(&self, by: Duration) {
        *held(&self.0) += by;
    }

    pub fn step_back(&self, by: Duration) {
        *held(&self.0) -= by;
    }
}

impl Clock for ManualClock {
    fn now(&self) -> OffsetDateTime {
        let passed = *held(&self.0);
        OffsetDateTime::UNIX_EPOCH + Duration::from_secs(NOW) + passed
    }
}

#[derive(Clone)]
pub struct FakeKeys {
    served: Arc<Mutex<Result<Vec<Value>, FetchError>>>,
    fetches: Arc<AtomicUsize>,
    stuck: Arc<watch::Sender<bool>>,
    broken: Arc<AtomicBool>,
}

impl FakeKeys {
    pub fn new(signers: &[&Signer]) -> Self {
        let keys = signers.iter().map(|signer| signer.jwk()).collect();
        Self {
            served: Arc::new(Mutex::new(Ok(keys))),
            fetches: Arc::default(),
            stuck: Arc::new(watch::Sender::new(false)),
            broken: Arc::default(),
        }
    }

    pub fn serve(&self, keys: Vec<Value>) {
        *held(&self.served) = Ok(keys);
    }

    pub fn fail(&self) {
        *held(&self.served) = Err(FetchError::Unreachable);
    }

    pub fn break_down(&self, broken: bool) {
        self.broken.store(broken, Ordering::SeqCst);
    }

    pub fn stick(&self) {
        self.stuck.send_replace(true);
    }

    pub fn release(&self) {
        self.stuck.send_replace(false);
    }

    pub fn fetches(&self) -> usize {
        self.fetches.load(Ordering::SeqCst)
    }
}

impl KeyFetcher for FakeKeys {
    async fn fetch(&self) -> Result<JwkSet, FetchError> {
        self.fetches.fetch_add(1, Ordering::SeqCst);
        let mut stuck = self.stuck.subscribe();
        drop(stuck.wait_for(|stuck| !stuck).await);
        assert!(!self.broken.load(Ordering::SeqCst), "the fetcher is broken");
        let keys = held(&self.served).clone()?;
        serde_json::from_value(json!({ "keys": keys })).map_err(|_| FetchError::Unreadable)
    }
}

pub async fn settle() {
    for _ in 0..100 {
        yield_now().await;
    }
}

pub fn spawn_many(
    validator: &Arc<Validator<FakeKeys, ManualClock>>,
    token: &str,
) -> JoinSet<Result<Claims, TokenError>> {
    let mut asked = JoinSet::new();
    for _ in 0..50 {
        let validator = Arc::clone(validator);
        let token = token.to_owned();
        asked.spawn(async move { validator.validate(&token).await });
    }
    asked
}
