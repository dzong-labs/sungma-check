use std::fmt;

use jsonwebtoken::{Header, Validation, dangerous::insecure_decode, jwk::KeyAlgorithm};
use serde::{
    Deserialize, Deserializer,
    de::{Error, IgnoredAny, MapAccess, Visitor},
};
use serde_json::{Map, Value};

use super::{Algorithm, keys::Key};

struct Claimed(Map<String, Value>);

impl<'de> Deserialize<'de> for Claimed {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Once;

        impl<'de> Visitor<'de> for Once {
            type Value = Claimed;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("an object that gives each member once")
            }

            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Claimed, A::Error> {
                let mut claims = Map::new();
                while let Some((name, value)) = map.next_entry::<String, Value>()? {
                    if claims.insert(name, value).is_some() {
                        return Err(Error::custom("a member is given twice"));
                    }
                }
                Ok(Claimed(claims))
            }
        }

        deserializer.deserialize_map(Once)
    }
}

pub(super) fn parse(token: &str) -> Option<(Header, Map<String, Value>)> {
    let token = insecure_decode::<Claimed>(token).ok()?;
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
