use std::{
    collections::{BTreeMap, HashMap},
    error::Error,
    fmt,
    net::{IpAddr, Ipv4Addr, SocketAddr},
    num::NonZeroU32,
    ops::RangeInclusive,
    path::PathBuf,
    time::Duration,
};

use axum::http::HeaderName;
use serde::{
    Deserialize,
    de::{
        IntoDeserializer,
        value::{self, StrDeserializer},
    },
};

use sungma_check::DepthLimit;

use crate::{
    ClientId,
    tokens::{self, Algorithm, LONGEST_ID, Url, is_secure},
};

const MOST_SKEW: Duration = Duration::from_secs(300);
const SHORTEST_RETRY: Duration = Duration::from_secs(1);
const EVENT_WAIT: Duration = Duration::from_secs(1);
const HEALTH_WAIT: Duration = Duration::from_secs(1);
const COUNT_INTERVAL: Duration = Duration::from_secs(60);
const REQUEST_WAIT: Duration = Duration::from_secs(10);
const STOP_WAIT: Duration = Duration::from_secs(30);
const LISTEN: SocketAddr = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 8080);
const ADDRESSES: NonZeroU32 = NonZeroU32::new(1000).unwrap();
const EVENTS: NonZeroU32 = NonZeroU32::new(1000).unwrap();

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Settings {
    pub tokens: tokens::Settings,
    pub rate_limit: RateLimit,
    pub event_wait: Duration,
    pub health_wait: Duration,
    pub refused: Refused,
    pub address_header: Option<HeaderName>,
    pub listen: SocketAddr,
    pub health_listen: Option<SocketAddr>,
    pub events_file: PathBuf,
    pub refused_events_file: PathBuf,
    pub log_format: LogFormat,
    pub depth_limit: DepthLimit,
    pub request_wait: Duration,
    pub stop_wait: Duration,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LogFormat {
    Json,
    Text,
}

impl LogFormat {
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Self::Json => "json",
            Self::Text => "text",
        }
    }

    fn named(name: &str) -> Option<Self> {
        [Self::Json, Self::Text]
            .into_iter()
            .find(|format| format.name() == name)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Refused {
    pub count_interval: Duration,
    pub addresses: NonZeroU32,
    pub events: NonZeroU32,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RateLimit {
    pub requests_per_second: NonZeroU32,
    pub clients: HashMap<ClientId, NonZeroU32>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Problems(pub Vec<String>);

impl fmt::Display for Problems {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for problem in &self.0 {
            writeln!(f, "- {problem}")?;
        }
        Ok(())
    }
}

impl Error for Problems {}

#[derive(Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
struct File {
    issuer: String,
    audience: String,
    jwks_url: Option<String>,
    algorithms: Option<Vec<String>>,
    clock_skew: Option<String>,
    jwks_max_age: Option<String>,
    jwks_refetch: Option<String>,
    jwks_retry: Option<String>,
    jwks_timeout: Option<String>,
    event_wait: Option<String>,
    health_wait: Option<String>,
    address_header: Option<String>,
    listen: Option<String>,
    health_listen: Option<String>,
    events_file: String,
    log_format: Option<String>,
    depth_limit: Option<u32>,
    request_wait: Option<String>,
    stop_wait: Option<String>,
    rate_limit: FileRateLimit,
    refused: FileRefused,
}

#[derive(Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
struct FileRefused {
    count_interval: Option<String>,
    addresses: Option<u32>,
    events: Option<u32>,
    events_file: String,
}

#[derive(Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
struct FileRateLimit {
    requests_per_second: u32,
    clients: BTreeMap<String, u32>,
}

impl Settings {
    pub fn from_toml(text: &str) -> Result<Self, Problems> {
        let file: File =
            toml::from_str(text).map_err(|error| Problems(vec![unparsed(text, &error)]))?;
        file.validate()
    }
}

impl File {
    fn validate(self) -> Result<Settings, Problems> {
        let mut problems = Vec::new();
        let mut tokens = tokens::Settings::new(self.issuer, self.audience);
        if tokens.issuer.is_empty() {
            problems.push("issuer is missing or empty".into());
        } else {
            if secure_address(&tokens.issuer).is_none() {
                problems.push("issuer must be an https address, or one on this machine".into());
            }
            if Url::parse(&tokens.issuer).is_ok_and(|address| holds_more(&address)) {
                problems.push("issuer must have no user info, query or fragment".into());
            }
        }
        if tokens.audience.is_empty() {
            problems.push("audience is missing or empty".into());
        }
        if let Some(address) = self.jwks_url {
            tokens.jwks_url = secure_address(&address);
            if tokens.jwks_url.is_none() {
                problems.push("jwks_url must be an https address, or one on this machine".into());
            }
        }
        if let Some(names) = self.algorithms {
            tokens.algorithms = algorithms(&names, &mut problems);
        }
        let address_header = self.address_header.and_then(|name| {
            let name = HeaderName::try_from(name).ok();
            if name.is_none() {
                problems.push("address_header is not a header name".into());
            }
            name
        });
        let mut count_interval = COUNT_INTERVAL;
        let mut event_wait = EVENT_WAIT;
        let mut health_wait = HEALTH_WAIT;
        let mut request_wait = REQUEST_WAIT;
        let mut stop_wait = STOP_WAIT;
        for (name, text, target) in [
            ("clock_skew", self.clock_skew, &mut tokens.clock_skew),
            ("jwks_max_age", self.jwks_max_age, &mut tokens.jwks_max_age),
            ("jwks_refetch", self.jwks_refetch, &mut tokens.jwks_refetch),
            ("jwks_retry", self.jwks_retry, &mut tokens.jwks_retry),
            ("jwks_timeout", self.jwks_timeout, &mut tokens.jwks_timeout),
            ("event_wait", self.event_wait, &mut event_wait),
            ("health_wait", self.health_wait, &mut health_wait),
            (
                "refused.count_interval",
                self.refused.count_interval,
                &mut count_interval,
            ),
            ("request_wait", self.request_wait, &mut request_wait),
            ("stop_wait", self.stop_wait, &mut stop_wait),
        ] {
            let Some(text) = text else { continue };
            match duration(&text) {
                Some(value) => *target = value,
                None => problems.push(format!(
                    "{name} is not a duration in the form [d.]hh:mm:ss[.fffffff]"
                )),
            }
        }
        check_durations(&tokens, event_wait, health_wait, &mut problems);
        let addresses = self
            .refused
            .addresses
            .map_or(Some(ADDRESSES), NonZeroU32::new);
        if addresses.is_none() {
            problems.push("refused.addresses must be above zero".into());
        }
        let events = self.refused.events.map_or(Some(EVENTS), NonZeroU32::new);
        if events.is_none() {
            problems.push("refused.events must be above zero".into());
        }
        let rate_limit = self.rate_limit.validate(&mut problems);
        let listen = self
            .listen
            .map_or(Some(LISTEN), |text| address("listen", &text, &mut problems));
        let health_listen = self
            .health_listen
            .and_then(|text| address("health_listen", &text, &mut problems));
        let events_file = file("events_file", &self.events_file, &mut problems);
        let refused_events_file = file(
            "refused.events_file",
            &self.refused.events_file,
            &mut problems,
        );
        if events_file.is_some() && events_file == refused_events_file {
            problems.push("refused.events_file must not be the same file as events_file".into());
        }
        let log_format = self
            .log_format
            .map_or(Some(LogFormat::Json), |name| LogFormat::named(&name));
        if log_format.is_none() {
            problems.push("log_format must be json or text".into());
        }
        let depth_limit = self
            .depth_limit
            .map_or(Some(DepthLimit::default()), |limit| {
                (limit > 0).then_some(DepthLimit(limit))
            });
        if depth_limit.is_none() {
            problems.push("depth_limit must be above zero".into());
        }
        for (name, value) in [
            ("refused.count_interval", count_interval),
            ("request_wait", request_wait),
            ("stop_wait", stop_wait),
        ] {
            if value.is_zero() {
                problems.push(format!("{name} must be above zero"));
            }
        }
        match (
            (rate_limit, addresses, events),
            (listen, log_format, depth_limit),
            (events_file, refused_events_file),
        ) {
            (
                (Some(rate_limit), Some(addresses), Some(events)),
                (Some(listen), Some(log_format), Some(depth_limit)),
                (Some(events_file), Some(refused_events_file)),
            ) if problems.is_empty() => Ok(Settings {
                tokens,
                rate_limit,
                event_wait,
                health_wait,
                refused: Refused {
                    count_interval,
                    addresses,
                    events,
                },
                address_header,
                listen,
                health_listen,
                events_file,
                refused_events_file,
                log_format,
                depth_limit,
                request_wait,
                stop_wait,
            }),
            _ => Err(Problems(problems)),
        }
    }
}

impl FileRateLimit {
    fn validate(self, problems: &mut Vec<String>) -> Option<RateLimit> {
        let rate = NonZeroU32::new(self.requests_per_second);
        if rate.is_none() {
            problems.push("rate_limit.requests_per_second must be above zero".into());
        }
        let mut clients = HashMap::new();
        for (client, own) in self.clients {
            if client.is_empty() || client.len() > LONGEST_ID {
                problems.push(format!(
                    "rate_limit.clients has a client id that is empty or longer than {LONGEST_ID} bytes"
                ));
            } else if let Some(own) = NonZeroU32::new(own) {
                clients.insert(ClientId(client), own);
            } else {
                problems.push(format!("rate_limit.clients.{client} must be above zero"));
            }
        }
        rate.map(|requests_per_second| RateLimit {
            requests_per_second,
            clients,
        })
    }
}

fn address(name: &str, text: &str, problems: &mut Vec<String>) -> Option<SocketAddr> {
    let address = text.parse().ok();
    if address.is_none() {
        problems.push(format!("{name} is not an IP address with a port"));
    }
    address
}

fn file(name: &str, path: &str, problems: &mut Vec<String>) -> Option<PathBuf> {
    if path.is_empty() {
        problems.push(format!("{name} is missing or empty"));
        return None;
    }
    Some(path.into())
}

fn secure_address(text: &str) -> Option<Url> {
    Url::parse(text).ok().filter(is_secure)
}

fn holds_more(address: &Url) -> bool {
    !address.username().is_empty()
        || address.password().is_some()
        || address.query().is_some()
        || address.fragment().is_some()
}

fn algorithms(names: &[String], problems: &mut Vec<String>) -> Vec<Algorithm> {
    if names.is_empty() {
        problems.push("algorithms is empty".into());
    }
    let known: Vec<_> = names.iter().filter_map(|name| algorithm(name)).collect();
    if known.len() < names.len() {
        problems.push("algorithms has one that is not a known asymmetric algorithm".into());
    }
    known
}

fn algorithm(name: &str) -> Option<Algorithm> {
    let name: StrDeserializer<'_, value::Error> = name.into_deserializer();
    Algorithm::deserialize(name).ok()
}

fn check_durations(
    tokens: &tokens::Settings,
    event_wait: Duration,
    health_wait: Duration,
    problems: &mut Vec<String>,
) {
    if tokens.clock_skew > MOST_SKEW {
        problems.push("clock_skew must be at most 5 minutes".into());
    }
    if tokens.jwks_retry < SHORTEST_RETRY {
        problems.push("jwks_retry must be at least 1 second".into());
    }
    for (name, value) in [
        ("jwks_max_age", tokens.jwks_max_age),
        ("jwks_refetch", tokens.jwks_refetch),
        ("jwks_timeout", tokens.jwks_timeout),
        ("event_wait", event_wait),
        ("health_wait", health_wait),
    ] {
        if value.is_zero() {
            problems.push(format!("{name} must be above zero"));
        }
    }
    if tokens.jwks_refetch >= tokens.jwks_max_age {
        problems.push("jwks_refetch must be shorter than jwks_max_age".into());
    }
    if tokens.jwks_retry >= tokens.jwks_max_age / 8 {
        problems.push("jwks_retry must be shorter than an eighth of jwks_max_age".into());
    }
}

fn duration(text: &str) -> Option<Duration> {
    let (head, rest) = text.split_once(':')?;
    let (days, hours) = match head.split_once('.') {
        Some((days, hours)) => (number(days, 1..=20)?, hours),
        None => (0, head),
    };
    let (minutes, rest) = rest.split_once(':')?;
    let (seconds, fraction) = rest.split_once('.').unwrap_or((rest, "0"));
    let hours = number(hours, 2..=2).filter(|hours| *hours < 24)?;
    let minutes = number(minutes, 2..=2).filter(|minutes| *minutes < 60)?;
    let seconds = number(seconds, 2..=2).filter(|seconds| *seconds < 60)?;
    number(fraction, 1..=7)?;
    let nanos = format!("{fraction:0<9}").parse().ok()?;
    let clock = hours * 3600 + minutes * 60 + seconds;
    let whole = days.checked_mul(86_400)?.checked_add(clock)?;
    Some(Duration::new(whole, nanos))
}

fn number(text: &str, lengths: RangeInclusive<usize>) -> Option<u64> {
    let digits = lengths.contains(&text.len()) && text.bytes().all(|byte| byte.is_ascii_digit());
    text.parse().ok().filter(|_| digits)
}

fn unparsed(text: &str, error: &toml::de::Error) -> String {
    let message = error.message();
    let Some(before) = error.span().and_then(|span| text.get(..span.start)) else {
        return message.into();
    };
    let number = before.split('\n').count();
    let key = text
        .split('\n')
        .nth(number - 1)
        .and_then(|line| line.split_once('='))
        .map_or_else(String::new, |(key, _)| format!(", {}", key.trim()));
    format!("line {number}{key}: {message}")
}
