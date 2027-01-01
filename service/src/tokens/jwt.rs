use jsonwebtoken::{Header, Validation, dangerous::insecure_decode, jwk::KeyAlgorithm};
use serde::de::IgnoredAny;
use serde_json::{Map, Value};

use super::{Algorithm, keys::Key};
use crate::object::Object;

pub(super) fn parse(token: &str) -> Option<(Header, Map<String, Value>)> {
    let token = insecure_decode::<Object>(token).ok()?;
    Some((token.header, token.claims.0))
}

pub(super) fn is_signed(token: &str, key: &Key, algorithm: Algorithm) -> bool {
    if key
        .jwk
        .common
        .key_algorithm
        .is_some_and(|declared| declared != KeyAlgorithm::from(algorithm.header()))
    {
        return false;
    }
    let Some(decoding) = &key.decoding else {
        return false;
    };
    let mut signature_only = Validation::new(algorithm.header());
    signature_only.validate_exp = false;
    signature_only.validate_aud = false;
    signature_only.required_spec_claims.clear();
    jsonwebtoken::decode::<IgnoredAny>(token, decoding, &signature_only).is_ok()
}
