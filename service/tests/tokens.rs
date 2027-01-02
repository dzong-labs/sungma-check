mod issuer;

use std::{convert::Infallible, sync::Arc, time::Duration};

use issuer::{
    AUDIENCE, FakeKeys, ISSUER, ManualClock, NOW, Signer, TestResult, claims, encode, with,
};
use jsonwebtoken::{EncodingKey, Header};
use serde_json::{Value, json};
use sungma_check::Identity;
use sungma_check_service::{
    ClientId,
    tokens::{Algorithm, Cause, Claims, FetchError, KeyState, Settings, TokenError, Validator},
};
use tokio::{
    task::{JoinHandle, JoinSet, yield_now},
    time::sleep,
};

const HOUR: Duration = Duration::from_secs(3600);
const REFETCH: Duration = Duration::from_secs(30);
const RETRY: Duration = Duration::from_secs(10);

struct Rig {
    validator: Arc<Validator<FakeKeys, ManualClock>>,
    keys: FakeKeys,
    clock: ManualClock,
}

fn settings() -> Settings {
    Settings::new(ISSUER.into(), AUDIENCE.into())
}

fn rig_with(settings: Settings, signers: &[&Signer]) -> Rig {
    let keys = FakeKeys::new(signers);
    let clock = ManualClock::default();
    let validator = Arc::new(Validator::new(settings, keys.clone(), clock.clone()));
    Rig {
        validator,
        keys,
        clock,
    }
}

fn rig(signers: &[&Signer]) -> Rig {
    rig_with(settings(), signers)
}

impl Rig {
    async fn validate(&self, token: &str) -> Result<Claims, TokenError> {
        self.validator.validate(token).await
    }

    async fn later(&self, signer: &Signer) -> TestResult<Result<Claims, TokenError>> {
        let token = signer.sign(&with(claims(), json!({ "exp": NOW + 100_000 }))?)?;
        Ok(self.validate(&token).await)
    }
}

fn alice() -> Claims {
    Claims {
        identity: Identity::new("alice"),
        client_id: ClientId("billing-client".into()),
    }
}

fn invalid(cause: Cause, identity: Option<&str>) -> TokenError {
    TokenError::Invalid {
        cause,
        identity: identity.map(Identity::new),
    }
}

const BADLY_SIGNED: TokenError = TokenError::Invalid {
    cause: Cause::BadlySigned,
    identity: None,
};

const CANNOT_TELL: TokenError = TokenError::CannotTell(FetchError::Unreachable);

#[tokio::test]
async fn a_valid_token_gives_the_identity_and_the_client() -> TestResult {
    let signer = Signer::new("k1")?;
    let rig = rig(&[&signer]);
    assert_eq!(rig.validate(&signer.sign(&claims())?).await, Ok(alice()));
    Ok(())
}

#[tokio::test]
async fn every_asymmetric_algorithm_is_checked_when_it_is_set() -> TestResult {
    use Algorithm::{ES256, ES384, EdDSA, PS256, PS384, PS512, RS256, RS384, RS512};
    for algorithm in [
        RS256, RS384, RS512, PS256, PS384, PS512, ES256, ES384, EdDSA,
    ] {
        let signer = Signer::of(algorithm, "k1")?;
        let mut settings = settings();
        settings.algorithms = vec![algorithm];
        let rig = rig_with(settings, &[&signer]);
        let token = signer.sign(&claims())?;
        assert_eq!(rig.validate(&token).await, Ok(alice()), "{algorithm:?}");
    }
    Ok(())
}

#[tokio::test]
async fn the_type_and_audience_take_their_other_forms() -> TestResult {
    let signer = Signer::new("k1")?;
    let rig = rig(&[&signer]);
    for typ in ["AT+JWT", "application/at+jwt", "Application/AT+JWT"] {
        let header = with(signer.header(), json!({ "typ": typ }))?;
        let token = signer.sign_parts(&header, &claims().to_string())?;
        assert_eq!(rig.validate(&token).await, Ok(alice()), "{typ}");
    }
    for changes in [
        json!({ "aud": ["other", AUDIENCE] }),
        json!({ "nbf": null }),
        json!({ "nbf": NOW + 300 }),
        json!({ "exp": NOW as f64 - 299.5 }),
        json!({ "anything": { "else": true } }),
    ] {
        let token = signer.sign(&with(claims(), changes.clone())?)?;
        assert_eq!(rig.validate(&token).await, Ok(alice()), "{changes}");
    }
    Ok(())
}

#[tokio::test]
async fn each_cause_is_told_and_names_the_identity_the_issuer_signed() -> TestResult {
    let signer = Signer::new("k1")?;
    let rig = rig(&[&signer]);
    let at_limit = "c".repeat(255);
    let past_limit = "c".repeat(256);
    let alice = Some("alice");
    let cases = [
        (json!({ "exp": NOW - 300 }), Cause::Expired, alice),
        (json!({ "exp": -1 }), Cause::Expired, alice),
        (json!({ "exp": null }), Cause::Malformed, alice),
        (json!({ "exp": "soon" }), Cause::Malformed, alice),
        (json!({ "nbf": NOW + 301 }), Cause::NotYetValid, alice),
        (json!({ "nbf": "0" }), Cause::Malformed, alice),
        (json!({ "aud": "other" }), Cause::ForAnotherService, alice),
        (json!({ "aud": [] }), Cause::ForAnotherService, alice),
        (json!({ "aud": ["other"] }), Cause::ForAnotherService, alice),
        (json!({ "aud": null }), Cause::ForAnotherService, alice),
        (json!({ "aud": 1 }), Cause::Malformed, alice),
        (json!({ "aud": [AUDIENCE, 1] }), Cause::Malformed, alice),
        (json!({ "sub": null }), Cause::WithoutSubject, None),
        (json!({ "sub": "" }), Cause::WithoutSubject, None),
        (json!({ "sub": 7 }), Cause::WithoutSubject, None),
        (json!({ "sub": past_limit }), Cause::PastLimit, None),
        (json!({ "sub": "é".repeat(128) }), Cause::PastLimit, None),
        (json!({ "client_id": null }), Cause::WithoutClientId, alice),
        (json!({ "client_id": "" }), Cause::WithoutClientId, alice),
        (json!({ "client_id": 7 }), Cause::WithoutClientId, alice),
        (json!({ "client_id": past_limit }), Cause::PastLimit, alice),
        (
            json!({ "sub": past_limit, "exp": NOW - 300 }),
            Cause::Expired,
            None,
        ),
    ];
    for (changes, cause, identity) in cases {
        let token = signer.sign(&with(claims(), changes.clone())?)?;
        let told = rig.validate(&token).await;
        assert_eq!(told, Err(invalid(cause, identity)), "{changes}");
    }
    let longest = with(claims(), json!({ "sub": at_limit, "client_id": at_limit }))?;
    let named = rig.validate(&signer.sign(&longest)?).await?;
    assert_eq!(named.identity.as_str(), at_limit);
    assert_eq!(named.client_id.0, at_limit);
    Ok(())
}

#[tokio::test]
async fn the_clock_skew_is_the_one_that_is_set() -> TestResult {
    let signer = Signer::new("k1")?;
    let mut settings = settings();
    settings.clock_skew = Duration::ZERO;
    let rig = rig_with(settings, &[&signer]);
    for (changes, told) in [
        (json!({ "nbf": NOW, "exp": NOW + 1 }), Ok(alice())),
        (
            json!({ "exp": NOW }),
            Err(invalid(Cause::Expired, Some("alice"))),
        ),
        (
            json!({ "nbf": NOW + 1 }),
            Err(invalid(Cause::NotYetValid, Some("alice"))),
        ),
    ] {
        let token = signer.sign(&with(claims(), changes.clone())?)?;
        assert_eq!(rig.validate(&token).await, told, "{changes}");
    }
    Ok(())
}

#[tokio::test]
async fn known_attacks_are_refused() -> TestResult {
    let signer = Signer::new("k1")?;
    let second = Signer::new("k2")?;
    let attacker = Signer::new("k1")?;
    let stranger = Signer::new("k9")?;
    let rig = rig(&[&signer, &second]);
    let good = signer.sign(&claims())?;
    let mut parts = good.split('.');
    let (Some(head), Some(body), Some(signature)) = (parts.next(), parts.next(), parts.next())
    else {
        return Err("a signed token has three parts".into());
    };
    let header = signer.header();
    let payload = claims().to_string();
    let headed = |changes: Value| -> TestResult<String> {
        signer.sign_parts(&with(header.clone(), changes)?, &payload)
    };
    let hmac = {
        let secret = EncodingKey::from_secret(signer.jwk().to_string().as_bytes())?;
        let mut header = Header::new(jsonwebtoken::Algorithm::HS256);
        header.typ = Some("at+jwt".into());
        header.kid = Some("k1".into());
        jsonwebtoken::encode(&header, &claims(), &secret)?
    };
    let unsigned = encode(json!({ "alg": "none", "typ": "at+jwt", "kid": "k1" }).to_string());
    let admin = encode(with(claims(), json!({ "sub": "admin" }))?.to_string());
    let twice = |name: &str, value: &str| -> TestResult<String> {
        let members = payload.strip_prefix('{').ok_or("an object")?;
        signer.sign_parts(&header, &format!(r#"{{"{name}":{value},{members}"#))
    };
    let malformed = invalid(Cause::Malformed, None);
    let wrong_type = invalid(Cause::Malformed, Some("alice"));
    let attacks = [
        (
            "alg none, unsigned",
            format!("{unsigned}.{body}."),
            &malformed,
        ),
        (
            "alg none, with a signature",
            format!("{unsigned}.{body}.{signature}"),
            &malformed,
        ),
        ("HMAC with the public key", hmac, &BADLY_SIGNED),
        (
            "an algorithm that isn't set",
            headed(json!({ "alg": "ES384" }))?,
            &BADLY_SIGNED,
        ),
        (
            "another key under the kid",
            attacker.sign(&claims())?,
            &BADLY_SIGNED,
        ),
        (
            "another issuer's key",
            stranger.sign(&claims())?,
            &BADLY_SIGNED,
        ),
        (
            "another issuer",
            stranger.sign(&with(claims(), json!({ "iss": "https://other.test" }))?)?,
            &BADLY_SIGNED,
        ),
        (
            "another issuer, signed with ours",
            signer.sign(&with(claims(), json!({ "iss": "https://other.test" }))?)?,
            &BADLY_SIGNED,
        ),
        (
            "the attacker's key in the header",
            attacker.sign_parts(
                &with(header.clone(), json!({ "jwk": attacker.jwk() }))?,
                &payload,
            )?,
            &BADLY_SIGNED,
        ),
        ("a kid swap", headed(json!({ "kid": "k2" }))?, &BADLY_SIGNED),
        ("no kid", headed(json!({ "kid": null }))?, &BADLY_SIGNED),
        (
            "a critical header",
            headed(json!({ "crit": ["exp"] }))?,
            &BADLY_SIGNED,
        ),
        ("an ID token", headed(json!({ "typ": "JWT" }))?, &wrong_type),
        ("no typ", headed(json!({ "typ": null }))?, &wrong_type),
        (
            "a tampered payload",
            format!("{head}.{admin}.{signature}"),
            &BADLY_SIGNED,
        ),
        ("no signature", format!("{head}.{body}."), &BADLY_SIGNED),
        (
            "a signature that isn't base64url",
            format!("{good}!"),
            &BADLY_SIGNED,
        ),
        ("sub twice", twice("sub", r#""admin""#)?, &malformed),
        ("exp twice", twice("exp", "9999999999")?, &malformed),
        (
            "iss twice",
            twice("iss", r#""https://other.test""#)?,
            &malformed,
        ),
        (
            "an iss that is an array",
            signer.sign(&with(claims(), json!({ "iss": [ISSUER] }))?)?,
            &malformed,
        ),
        (
            "no iss",
            signer.sign(&with(claims(), json!({ "iss": null }))?)?,
            &malformed,
        ),
        (
            "a payload that isn't an object",
            signer.sign(&json!([ISSUER]))?,
            &malformed,
        ),
        (
            "a payload that isn't JSON",
            signer.sign_parts(&header, "not JSON")?,
            &malformed,
        ),
        ("two parts", format!("{head}.{body}"), &malformed),
        ("four parts", format!("{good}.{signature}"), &malformed),
        ("nothing", String::new(), &malformed),
    ];
    assert_eq!(rig.validate(&good).await, Ok(alice()));
    for (name, token, told) in attacks {
        assert_eq!(rig.validate(&token).await.as_ref(), Err(told), "{name}");
    }
    Ok(())
}

#[tokio::test]
async fn a_key_is_used_only_as_it_is_declared() -> TestResult {
    let signer = Signer::new("k1")?;
    let other = Signer::new("k2")?;
    for changes in [
        json!({ "alg": "ES384" }),
        json!({ "use": "enc" }),
        json!({ "kid": null }),
    ] {
        let rig = rig(&[]);
        let changed = with(signer.jwk(), changes.clone())?;
        rig.keys.serve(vec![changed, other.jwk()]);
        let told = rig.validate(&signer.sign(&claims())?).await;
        assert_eq!(told, Err(BADLY_SIGNED), "{changes}");
    }
    for other in [Algorithm::ES384, Algorithm::EdDSA, Algorithm::RS256] {
        let rig = rig(&[&Signer::of(other, "k1")?]);
        let told = rig.validate(&signer.sign(&claims())?).await;
        assert_eq!(told, Err(BADLY_SIGNED), "{other:?}");
    }
    let rig = rig(&[]);
    let declared = with(signer.jwk(), json!({ "alg": "ES256", "use": "sig" }))?;
    rig.keys.serve(vec![declared]);
    assert_eq!(rig.validate(&signer.sign(&claims())?).await, Ok(alice()));
    Ok(())
}

#[tokio::test]
async fn a_new_key_is_fetched_when_the_refetch_time_has_passed() -> TestResult {
    let old = Signer::new("k1")?;
    let new = Signer::new("k2")?;
    let rig = rig(&[&old]);
    assert_eq!(rig.later(&old).await?, Ok(alice()));
    rig.keys.serve(vec![new.jwk()]);
    rig.clock.advance(REFETCH - Duration::from_secs(1));
    assert_eq!(rig.later(&new).await?, Err(BADLY_SIGNED));
    assert_eq!(rig.keys.fetches(), 1);
    rig.clock.advance(Duration::from_secs(1));
    assert_eq!(rig.later(&new).await?, Ok(alice()));
    assert_eq!(rig.later(&old).await?, Err(BADLY_SIGNED));
    assert_eq!(rig.keys.fetches(), 2);
    Ok(())
}

#[tokio::test]
async fn a_key_replaced_under_its_kid_is_fetched_again() -> TestResult {
    let old = Signer::new("k1")?;
    let new = Signer::new("k1")?;
    let rig = rig(&[&old]);
    assert_eq!(rig.later(&old).await?, Ok(alice()));
    rig.keys.serve(vec![new.jwk()]);
    assert_eq!(rig.later(&new).await?, Err(BADLY_SIGNED));
    rig.clock.advance(REFETCH);
    assert_eq!(rig.later(&new).await?, Ok(alice()));
    assert_eq!(rig.keys.fetches(), 2);
    rig.keys.fail();
    rig.clock.advance(REFETCH);
    assert_eq!(rig.later(&old).await?, Err(BADLY_SIGNED));
    assert_eq!(rig.later(&new).await?, Ok(alice()));
    assert_eq!(rig.keys.fetches(), 3);
    Ok(())
}

#[tokio::test]
async fn an_outage_keeps_held_keys_until_their_age_and_cannot_tell_of_others() -> TestResult {
    let held = Signer::new("k1")?;
    let unknown = Signer::new("k2")?;
    let rig = rig(&[&held]);
    assert_eq!(rig.later(&held).await?, Ok(alice()));
    rig.keys.fail();
    rig.clock.advance(REFETCH);
    assert_eq!(rig.later(&unknown).await?, Err(CANNOT_TELL));
    assert_eq!(rig.keys.fetches(), 2);
    let failing = KeyState::Failing(FetchError::Unreachable);
    assert_eq!(rig.validator.key_state(), failing);
    rig.clock.advance(RETRY - Duration::from_secs(1));
    assert_eq!(rig.later(&unknown).await?, Err(CANNOT_TELL));
    assert_eq!(rig.later(&held).await?, Ok(alice()));
    assert_eq!(rig.keys.fetches(), 2);
    rig.clock.advance(HOUR - REFETCH - RETRY);
    assert_eq!(rig.later(&held).await?, Ok(alice()));
    rig.clock.advance(Duration::from_secs(1));
    assert_eq!(rig.later(&held).await?, Err(CANNOT_TELL));
    let unusable = KeyState::Unusable(Some(FetchError::Unreachable));
    assert_eq!(rig.validator.key_state(), unusable);
    rig.keys.serve(vec![held.jwk()]);
    rig.clock.advance(RETRY);
    assert_eq!(rig.later(&held).await?, Ok(alice()));
    assert_eq!(rig.later(&unknown).await?, Err(BADLY_SIGNED));
    assert_eq!(rig.validator.key_state(), KeyState::Fresh);
    Ok(())
}

#[tokio::test]
async fn keys_never_fetched_cannot_tell_and_are_retried() -> TestResult {
    let signer = Signer::new("k1")?;
    let rig = rig(&[&signer]);
    rig.keys.fail();
    let token = signer.sign(&claims())?;
    assert_eq!(rig.validator.key_state(), KeyState::Unusable(None));
    assert_eq!(rig.validate(&token).await, Err(CANNOT_TELL));
    rig.keys.serve(vec![signer.jwk()]);
    assert_eq!(rig.validate(&token).await, Err(CANNOT_TELL));
    assert_eq!(rig.keys.fetches(), 1);
    rig.clock.advance(RETRY);
    assert_eq!(rig.validate(&token).await, Ok(alice()));
    assert_eq!(rig.keys.fetches(), 2);
    Ok(())
}

#[tokio::test]
async fn keys_are_renewed_ahead_of_their_age() -> TestResult {
    let signer = Signer::new("k1")?;
    let rig = rig(&[&signer]);
    assert_eq!(rig.validator.refresh_due().await, Ok(()));
    assert_eq!(rig.validator.key_state(), KeyState::Fresh);
    let renew_at = HOUR * 3 / 4;
    rig.clock.advance(renew_at - Duration::from_secs(1));
    assert_eq!(rig.validator.refresh_due().await, Ok(()));
    assert_eq!(rig.keys.fetches(), 1);
    rig.clock.advance(Duration::from_secs(1));
    rig.keys.fail();
    let failed = rig.validator.refresh_due().await;
    assert_eq!(failed, Err(FetchError::Unreachable));
    assert_eq!(rig.validator.refresh_due().await, Ok(()));
    assert_eq!(rig.keys.fetches(), 2);
    let failing = KeyState::Failing(FetchError::Unreachable);
    assert_eq!(rig.validator.key_state(), failing);
    rig.keys.serve(vec![signer.jwk()]);
    rig.clock.advance(RETRY);
    assert_eq!(rig.validator.refresh_due().await, Ok(()));
    assert_eq!(rig.keys.fetches(), 3);
    rig.clock.advance(HOUR - Duration::from_secs(1));
    assert_eq!(rig.validator.key_state(), KeyState::Fresh);
    rig.clock.advance(Duration::from_secs(1));
    assert_eq!(rig.validator.key_state(), KeyState::Unusable(None));
    Ok(())
}

impl Rig {
    fn renew(&self) -> JoinHandle<Infallible> {
        let validator = Arc::clone(&self.validator);
        tokio::spawn(async move { validator.keep_renewed().await })
    }

    async fn pass(&self, time: Duration) {
        self.clock.advance(time);
        sleep(time).await;
        settle().await;
    }
}

#[tokio::test(start_paused = true)]
async fn the_keys_are_renewed_for_as_long_as_it_runs_whatever_fails() -> TestResult {
    let signer = Signer::new("k1")?;
    let rig = rig(&[&signer]);
    rig.keys.fail();
    let renewing = rig.renew();
    settle().await;
    assert_eq!(rig.keys.fetches(), 1);
    let unreachable = Some(FetchError::Unreachable);
    assert_eq!(rig.validator.key_state(), KeyState::Unusable(unreachable));
    rig.pass(RETRY - Duration::from_millis(1)).await;
    assert_eq!(rig.keys.fetches(), 1);
    rig.keys.serve(vec![signer.jwk()]);
    rig.pass(Duration::from_millis(1)).await;
    assert_eq!(rig.keys.fetches(), 2);
    assert_eq!(rig.validator.key_state(), KeyState::Fresh);
    rig.pass(RETRY).await;
    assert_eq!(rig.keys.fetches(), 2);
    rig.keys.fail();
    rig.pass(HOUR * 3 / 4).await;
    assert_eq!(rig.keys.fetches(), 3);
    let failing = KeyState::Failing(FetchError::Unreachable);
    assert_eq!(rig.validator.key_state(), failing);
    rig.keys.serve(vec![signer.jwk()]);
    rig.pass(RETRY).await;
    assert_eq!(rig.keys.fetches(), 4);
    assert_eq!(rig.validator.key_state(), KeyState::Fresh);
    assert!(!renewing.is_finished());
    Ok(())
}

#[tokio::test]
async fn a_failed_fetch_is_due_again_while_the_keys_are_young() -> TestResult {
    let signer = Signer::new("k1")?;
    let other = Signer::new("k2")?;
    let rig = rig(&[&signer]);
    assert_eq!(rig.validator.refresh_due().await, Ok(()));
    rig.keys.fail();
    rig.clock.advance(REFETCH);
    let unheld = other.sign(&claims())?;
    assert_eq!(rig.validate(&unheld).await, Err(CANNOT_TELL));
    rig.keys.serve(vec![signer.jwk()]);
    assert_eq!(rig.validator.refresh_due().await, Ok(()));
    assert_eq!(rig.keys.fetches(), 2);
    rig.clock.advance(RETRY);
    assert_eq!(rig.validator.refresh_due().await, Ok(()));
    assert_eq!(rig.keys.fetches(), 3);
    assert_eq!(rig.validator.key_state(), KeyState::Fresh);
    Ok(())
}

#[tokio::test]
async fn keys_age_from_the_start_of_their_fetch() -> TestResult {
    let signer = Signer::new("k1")?;
    let rig = rig(&[&signer]);
    rig.keys.stick();
    let asked = spawn_many(&rig, &signer.sign(&claims())?);
    settle().await;
    rig.clock.advance(RETRY);
    rig.keys.release();
    asked.join_all().await;
    rig.clock.advance(HOUR - RETRY);
    assert_eq!(rig.validator.key_state(), KeyState::Unusable(None));
    Ok(())
}

#[tokio::test]
async fn a_fetch_that_breaks_down_is_a_failure_even_when_nobody_waits() -> TestResult {
    let signer = Signer::new("k1")?;
    let rig = rig(&[&signer]);
    let token = signer.sign(&claims())?;
    rig.keys.break_down(true);
    rig.keys.stick();
    let mut asked = spawn_many(&rig, &token);
    settle().await;
    asked.shutdown().await;
    rig.keys.release();
    settle().await;
    let unfinished = Some(FetchError::Unfinished);
    assert_eq!(rig.validator.key_state(), KeyState::Unusable(unfinished));
    rig.keys.break_down(false);
    assert!(rig.validate(&token).await.is_err());
    assert_eq!(rig.keys.fetches(), 1);
    rig.clock.advance(RETRY);
    assert_eq!(rig.validate(&token).await, Ok(alice()));
    Ok(())
}

#[tokio::test]
async fn a_set_without_a_usable_key_is_a_failed_fetch() -> TestResult {
    let signer = Signer::new("k1")?;
    for served in [
        vec![],
        vec![with(signer.jwk(), json!({ "kid": null }))?],
        vec![with(signer.jwk(), json!({ "use": "enc" }))?],
    ] {
        let rig = rig(&[&signer]);
        assert_eq!(rig.later(&signer).await?, Ok(alice()));
        rig.keys.serve(served);
        rig.clock.advance(HOUR * 3 / 4);
        let failed = rig.validator.refresh_due().await;
        assert_eq!(failed, Err(FetchError::NoKeys));
        assert_eq!(rig.later(&signer).await?, Ok(alice()));
    }
    Ok(())
}

#[tokio::test]
async fn keys_are_fetched_again_when_the_clock_goes_back() -> TestResult {
    let old = Signer::new("k1")?;
    let new = Signer::new("k2")?;
    let rig = rig(&[&old]);
    rig.clock.advance(HOUR * 24);
    assert_eq!(rig.validator.refresh_due().await, Ok(()));
    rig.keys.serve(vec![new.jwk()]);
    rig.clock.step_back(HOUR * 23);
    assert_eq!(rig.validator.key_state(), KeyState::Unusable(None));
    assert_eq!(rig.later(&old).await?, Err(BADLY_SIGNED));
    assert_eq!(rig.later(&new).await?, Ok(alice()));
    assert_eq!(rig.keys.fetches(), 2);
    rig.keys.fail();
    rig.clock.advance(HOUR);
    assert_eq!(rig.later(&new).await?, Err(CANNOT_TELL));
    rig.keys.serve(vec![new.jwk()]);
    rig.clock.step_back(HOUR / 2);
    assert_eq!(rig.later(&new).await?, Ok(alice()));
    Ok(())
}

async fn settle() {
    for _ in 0..100 {
        yield_now().await;
    }
}

fn spawn_many(rig: &Rig, token: &str) -> JoinSet<Result<Claims, TokenError>> {
    let mut asked = JoinSet::new();
    for _ in 0..50 {
        let validator = Arc::clone(&rig.validator);
        let token = token.to_owned();
        asked.spawn(async move { validator.validate(&token).await });
    }
    asked
}

#[tokio::test]
async fn many_unknown_kids_at_once_cause_one_fetch() -> TestResult {
    let held = Signer::new("k1")?;
    let new = Signer::new("k2")?;
    let unknown = Signer::new("k3")?;
    for fails in [false, true] {
        let rig = rig(&[&held]);
        rig.validate(&held.sign(&claims())?).await?;
        rig.clock.advance(REFETCH);
        rig.keys.serve(vec![held.jwk(), new.jwk()]);
        if fails {
            rig.keys.fail();
        }
        rig.keys.stick();
        let asked = spawn_many(&rig, &unknown.sign(&claims())?);
        settle().await;
        rig.keys.release();
        let told = if fails { CANNOT_TELL } else { BADLY_SIGNED };
        for result in asked.join_all().await {
            assert_eq!(result.as_ref(), Err(&told));
        }
        assert_eq!(rig.keys.fetches(), 2);
    }
    Ok(())
}

#[tokio::test]
async fn a_fetch_that_fails_late_is_not_retried_by_those_who_waited() -> TestResult {
    let unknown = Signer::new("k1")?;
    let rig = rig(&[]);
    rig.keys.stick();
    let asked = spawn_many(&rig, &unknown.sign(&claims())?);
    settle().await;
    rig.clock.advance(RETRY);
    rig.keys.fail();
    rig.keys.release();
    for result in asked.join_all().await {
        assert_eq!(result, Err(CANNOT_TELL));
    }
    assert_eq!(rig.keys.fetches(), 1);
    Ok(())
}

#[tokio::test]
async fn a_held_key_works_while_a_fetch_is_stuck() -> TestResult {
    let held = Signer::new("k1")?;
    let unknown = Signer::new("k2")?;
    let rig = rig(&[&held]);
    let token = held.sign(&claims())?;
    rig.validate(&token).await?;
    rig.clock.advance(REFETCH);
    rig.keys.stick();
    let asked = spawn_many(&rig, &unknown.sign(&claims())?);
    settle().await;
    assert_eq!(rig.keys.fetches(), 2);
    assert_eq!(rig.validate(&token).await, Ok(alice()));
    assert_eq!(rig.validator.key_state(), KeyState::Fresh);
    rig.keys.release();
    asked.join_all().await;
    Ok(())
}

#[tokio::test]
async fn a_caller_that_leaves_does_not_stop_the_fetch() -> TestResult {
    let signer = Signer::new("k1")?;
    let rig = rig(&[&signer]);
    let token = signer.sign(&claims())?;
    rig.keys.stick();
    let mut asked = spawn_many(&rig, &token);
    settle().await;
    asked.shutdown().await;
    rig.keys.release();
    settle().await;
    assert_eq!(rig.validator.key_state(), KeyState::Fresh);
    assert_eq!(rig.validate(&token).await, Ok(alice()));
    assert_eq!(rig.keys.fetches(), 1);
    Ok(())
}

#[tokio::test]
async fn nothing_of_a_token_is_shown() -> TestResult {
    let signer = Signer::new("kid-secret")?;
    let stranger = Signer::new("kid-unknown")?;
    let rig = rig(&[&signer]);
    let marked = json!({
        "sub": "sub-secret",
        "client_id": "client-secret",
        "jti": "jti-secret",
    });
    let claimed = with(claims(), marked)?;
    let changed =
        |changes: Value| -> TestResult<String> { signer.sign(&with(claimed.clone(), changes)?) };
    let tokens = [
        changed(json!({}))?,
        changed(json!({ "exp": NOW - 300 }))?,
        changed(json!({ "aud": "aud-secret" }))?,
        changed(json!({ "iss": "https://iss-secret.test" }))?,
        changed(json!({ "exp": "exp-secret" }))?,
        changed(json!({ "sub": "sub-secret".repeat(30) }))?,
        changed(json!({ "client_id": "client-secret".repeat(30) }))?,
        stranger.sign(&claimed)?,
        signer.sign_parts(&signer.header(), r#"{"sub-secret":1,"sub-secret":2}"#)?,
        "token-secret".to_owned(),
    ];
    for token in &tokens {
        let result = rig.validate(token).await;
        let mut shown = format!("{result:?}");
        if let Err(error) = &result {
            shown.push_str(&error.to_string());
        }
        assert!(!shown.contains("secret"), "{shown}");
        for part in token.split('.') {
            assert!(!shown.contains(part), "{shown}");
        }
    }
    Ok(())
}

#[test]
fn a_token_that_is_shown_names_nobody() -> TestResult {
    assert_eq!(format!("{:?}", alice()), "Claims { .. }");
    assert_eq!(
        format!("{:?}", invalid(Cause::Expired, Some("alice"))),
        "Invalid { cause: Expired, .. }"
    );
    assert_eq!(
        format!("{CANNOT_TELL:?}"),
        format!("CannotTell({:?})", FetchError::Unreachable)
    );
    Ok(())
}

#[test]
fn each_error_says_what_it_is() -> TestResult {
    let causes = [
        Cause::Missing,
        Cause::Malformed,
        Cause::BadlySigned,
        Cause::Expired,
        Cause::NotYetValid,
        Cause::ForAnotherService,
        Cause::WithoutSubject,
        Cause::WithoutClientId,
        Cause::PastLimit,
    ];
    let mut texts: Vec<String> = causes
        .into_iter()
        .map(|cause| invalid(cause, Some("alice")).to_string())
        .collect();
    let fetches = [
        FetchError::Client,
        FetchError::Unreachable,
        FetchError::TimedOut,
        FetchError::Redirect,
        FetchError::Status(500),
        FetchError::TooLarge,
        FetchError::Unreadable,
        FetchError::OtherIssuer,
        FetchError::KeysAddress,
        FetchError::Insecure,
        FetchError::NoKeys,
        FetchError::Unfinished,
    ];
    texts.extend(fetches.map(|error| TokenError::CannotTell(error).to_string()));
    assert!(texts.iter().all(|text| !text.contains("alice")));
    let all = texts.len();
    texts.sort();
    texts.dedup();
    assert_eq!(texts.len(), all);
    Ok(())
}

#[test]
fn the_settings_start_from_their_defaults() -> TestResult {
    let settings = settings();
    assert_eq!(settings.jwks_url, None);
    assert_eq!(settings.algorithms, [Algorithm::ES256]);
    assert_eq!(settings.clock_skew, Duration::from_secs(300));
    assert_eq!(settings.jwks_max_age, HOUR);
    assert_eq!(settings.jwks_refetch, REFETCH);
    assert_eq!(settings.jwks_retry, RETRY);
    assert_eq!(settings.jwks_timeout, Duration::from_secs(10));
    Ok(())
}
