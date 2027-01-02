use std::{collections::HashMap, error::Error, num::NonZeroU32, path::PathBuf, time::Duration};

use sungma_check::DepthLimit;
use sungma_check_service::{
    ClientId,
    settings::{LogFormat, Problems, RateLimit, Refused, Settings},
    tokens::{self, Algorithm, Url},
};

type TestResult = Result<(), Box<dyn Error>>;

const LEAST: &str = r#"
issuer = "https://issuer.test"
audience = "check"
events_file = "events.jsonl"
refused.events_file = "refused.jsonl"
[rate_limit]
requests_per_second = 100
"#;

fn with(line: &str) -> String {
    format!("{line}\n{LEAST}")
}

fn problems(text: &str) -> Vec<String> {
    Settings::from_toml(text)
        .err()
        .map_or_else(Vec::new, |problems| problems.0)
}

fn rate(requests: u32) -> Result<NonZeroU32, &'static str> {
    NonZeroU32::new(requests).ok_or("a rate of zero")
}

#[test]
fn the_least_file_takes_the_defaults() -> TestResult {
    let expected = Settings {
        tokens: tokens::Settings::new("https://issuer.test".into(), "check".into()),
        rate_limit: RateLimit {
            requests_per_second: rate(100)?,
            clients: HashMap::new(),
        },
        event_wait: Duration::from_secs(1),
        health_wait: Duration::from_secs(1),
        refused: Refused {
            count_interval: Duration::from_secs(60),
            addresses: rate(1000)?,
            events: rate(1000)?,
        },
        address_header: None,
        listen: "127.0.0.1:8080".parse()?,
        health_listen: None,
        events_file: PathBuf::from("events.jsonl"),
        refused_events_file: PathBuf::from("refused.jsonl"),
        log_format: LogFormat::Json,
        depth_limit: DepthLimit(100),
        request_wait: Duration::from_secs(10),
        stop_wait: Duration::from_secs(30),
    };
    assert_eq!(Settings::from_toml(LEAST)?, expected);
    Ok(())
}

#[test]
fn the_example_loads_with_everything_it_sets() -> TestResult {
    let settings = Settings::from_toml(include_str!("../examples/check.toml"))?;
    let issuer = "https://idp.example.com";
    let mut expected = tokens::Settings::new(issuer.into(), "sungma-check".into());
    expected.jwks_url = Some(Url::parse(&format!("{issuer}/jwks.json"))?);
    expected.clock_skew = Duration::from_secs(30);
    assert_eq!(settings.tokens, expected);
    assert_eq!(settings.event_wait, Duration::from_secs(1));
    assert_eq!(settings.health_wait, Duration::from_secs(1));
    assert_eq!(settings.rate_limit.requests_per_second, rate(100)?);
    let clients = HashMap::from([(ClientId("billing".into()), rate(500)?)]);
    assert_eq!(settings.rate_limit.clients, clients);
    assert_eq!(settings.refused.count_interval, Duration::from_secs(60));
    assert_eq!(settings.refused.addresses, rate(1000)?);
    assert_eq!(settings.refused.events, rate(1000)?);
    assert_eq!(settings.address_header, None);
    assert_eq!(settings.listen, "127.0.0.1:8080".parse()?);
    assert_eq!(settings.health_listen, Some("127.0.0.1:8081".parse()?));
    assert_eq!(settings.events_file, PathBuf::from("events.jsonl"));
    assert_eq!(settings.refused_events_file, PathBuf::from("refused.jsonl"));
    assert_eq!(settings.log_format, LogFormat::Json);
    assert_eq!(settings.depth_limit, DepthLimit(100));
    assert_eq!(settings.request_wait, Duration::from_secs(10));
    assert_eq!(settings.stop_wait, Duration::from_secs(30));
    Ok(())
}

#[test]
fn every_setting_is_read() -> TestResult {
    let settings = Settings::from_toml(&with(
        r#"algorithms = ["RS256", "RS384", "RS512", "PS256", "PS384", "PS512", "ES256", "ES384", "EdDSA"]
clock_skew = "00:00:01"
jwks_max_age = "00:10:00"
jwks_refetch = "00:00:02"
jwks_retry = "00:00:03"
jwks_timeout = "00:00:04"
event_wait = "00:00:05"
health_wait = "00:00:06"
address_header = "X-Forwarded-For"
refused.count_interval = "00:00:07"
refused.addresses = 8
refused.events = 13
listen = "[::1]:9000"
health_listen = "0.0.0.0:9001"
log_format = "text"
depth_limit = 9
request_wait = "00:00:11"
stop_wait = "00:00:12""#,
    ))?;
    assert_eq!(
        settings.refused,
        Refused {
            count_interval: Duration::from_secs(7),
            addresses: rate(8)?,
            events: rate(13)?,
        }
    );
    let header = settings.address_header.as_ref().map(ToString::to_string);
    assert_eq!(header.as_deref(), Some("x-forwarded-for"));
    let tokens = settings.tokens;
    assert_eq!(
        tokens.algorithms,
        [
            Algorithm::RS256,
            Algorithm::RS384,
            Algorithm::RS512,
            Algorithm::PS256,
            Algorithm::PS384,
            Algorithm::PS512,
            Algorithm::ES256,
            Algorithm::ES384,
            Algorithm::EdDSA,
        ]
    );
    assert_eq!(tokens.clock_skew, Duration::from_secs(1));
    assert_eq!(tokens.jwks_max_age, Duration::from_secs(600));
    assert_eq!(tokens.jwks_refetch, Duration::from_secs(2));
    assert_eq!(tokens.jwks_retry, Duration::from_secs(3));
    assert_eq!(tokens.jwks_timeout, Duration::from_secs(4));
    assert_eq!(settings.event_wait, Duration::from_secs(5));
    assert_eq!(settings.health_wait, Duration::from_secs(6));
    assert_eq!(settings.listen, "[::1]:9000".parse()?);
    assert_eq!(settings.health_listen, Some("0.0.0.0:9001".parse()?));
    assert_eq!(settings.log_format, LogFormat::Text);
    assert_eq!(settings.depth_limit, DepthLimit(9));
    assert_eq!(settings.request_wait, Duration::from_secs(11));
    assert_eq!(settings.stop_wait, Duration::from_secs(12));
    Ok(())
}

#[test]
fn a_duration_is_days_hours_minutes_seconds_and_a_fraction() -> TestResult {
    for (text, expected) in [
        ("00:00:01", Duration::from_secs(1)),
        ("00:00:59", Duration::from_secs(59)),
        ("00:59:00", Duration::from_secs(59 * 60)),
        ("23:00:00", Duration::from_secs(23 * 3600)),
        ("1.00:00:00", Duration::from_secs(86_400)),
        ("2.03:04:05.6", Duration::new(183_845, 600_000_000)),
        ("00:00:00.5", Duration::from_millis(500)),
        ("00:00:00.05", Duration::from_millis(50)),
        ("00:00:00.0000001", Duration::from_nanos(100)),
        ("00:00:00.1234567", Duration::from_nanos(123_456_700)),
    ] {
        let settings = Settings::from_toml(&with(&format!("event_wait = \"{text}\"")))
            .map_err(|problems| format!("{text}: {problems}"))?;
        assert_eq!(settings.event_wait, expected, "{text}");
    }
    Ok(())
}

#[test]
fn anything_else_is_not_a_duration() {
    let expected = ["event_wait is not a duration in the form [d.]hh:mm:ss[.fffffff]"];
    for text in [
        "",
        "1s",
        "00:01",
        "0:00:01",
        "000:00:01",
        "00:0:01",
        "00:00:1",
        "24:00:00",
        "00:60:00",
        "00:00:60",
        "+0:00:01",
        "00:00:01 ",
        ".00:00:01",
        "1.:00:01",
        "00:00:01.",
        "00:00:00.12345678",
        "00:00:00.-1",
        "00:00:00:01",
        "a.00:00:01",
        "999999999999999999999.00:00:00",
        "999999999999999999.00:00:00",
        "213503982334601.07:00:16",
    ] {
        assert_eq!(
            problems(&with(&format!("event_wait = \"{text}\""))),
            expected,
            "{text:?}"
        );
    }
}

#[test]
fn each_problem_is_named() {
    let long = "c".repeat(256);
    for (text, expected) in [
        (
            LEAST.replace("https://issuer.test", ""),
            "issuer is missing or empty".into(),
        ),
        (
            LEAST.replace("https://issuer.test", "http://issuer.test"),
            "issuer must be an https address, or one on this machine".into(),
        ),
        (
            LEAST.replace("https://issuer.test", "issuer"),
            "issuer must be an https address, or one on this machine".into(),
        ),
        (
            LEAST.replace("audience = \"check\"", ""),
            "audience is missing or empty".to_owned(),
        ),
        (
            with("jwks_url = \"http://issuer.test/jwks\""),
            "jwks_url must be an https address, or one on this machine".into(),
        ),
        (
            with("jwks_url = \"ftp://localhost/jwks\""),
            "jwks_url must be an https address, or one on this machine".into(),
        ),
        (
            with("jwks_url = \"\""),
            "jwks_url must be an https address, or one on this machine".into(),
        ),
        (with("algorithms = []"), "algorithms is empty".into()),
        (
            with("algorithms = [\"ES256\", \"HS256\"]"),
            "algorithms has one that is not a known asymmetric algorithm".into(),
        ),
        (
            with("clock_skew = \"00:05:00.0000001\""),
            "clock_skew must be at most 5 minutes".into(),
        ),
        (
            with("jwks_timeout = \"00:00:00\""),
            "jwks_timeout must be above zero".into(),
        ),
        (
            with("event_wait = \"00:00:00\""),
            "event_wait must be above zero".into(),
        ),
        (
            with("health_wait = \"00:00:00\""),
            "health_wait must be above zero".into(),
        ),
        (
            with("health_wait = \"1s\""),
            "health_wait is not a duration in the form [d.]hh:mm:ss[.fffffff]".into(),
        ),
        (
            with("refused.count_interval = \"00:00:00\""),
            "refused.count_interval must be above zero".into(),
        ),
        (
            with("refused.count_interval = \"1m\""),
            "refused.count_interval is not a duration in the form [d.]hh:mm:ss[.fffffff]".into(),
        ),
        (
            with("refused.addresses = 0"),
            "refused.addresses must be above zero".into(),
        ),
        (
            with("refused.events = 0"),
            "refused.events must be above zero".into(),
        ),
        (
            with("depth_limit = 0"),
            "depth_limit must be above zero".into(),
        ),
        (
            with("request_wait = \"00:00:00\""),
            "request_wait must be above zero".into(),
        ),
        (
            with("request_wait = \"10\""),
            "request_wait is not a duration in the form [d.]hh:mm:ss[.fffffff]".into(),
        ),
        (
            with("stop_wait = \"00:00:00\""),
            "stop_wait must be above zero".into(),
        ),
        (
            with("stop_wait = \"\""),
            "stop_wait is not a duration in the form [d.]hh:mm:ss[.fffffff]".into(),
        ),
        (
            with("log_format = \"JSON\""),
            "log_format must be json or text".into(),
        ),
        (
            with("log_format = \"\""),
            "log_format must be json or text".into(),
        ),
        (
            with("listen = \"localhost:8080\""),
            "listen is not an IP address with a port".into(),
        ),
        (
            with("listen = \"127.0.0.1\""),
            "listen is not an IP address with a port".into(),
        ),
        (
            with("health_listen = \"8081\""),
            "health_listen is not an IP address with a port".into(),
        ),
        (
            LEAST.replace("\"events.jsonl\"", "\"\""),
            "events_file is missing or empty".into(),
        ),
        (
            LEAST.replace("refused.events_file = \"refused.jsonl\"", ""),
            "refused.events_file is missing or empty".into(),
        ),
        (
            LEAST.replace("\"refused.jsonl\"", "\"events.jsonl\""),
            "refused.events_file must not be the same file as events_file".into(),
        ),
        (
            with("address_header = \"\""),
            "address_header is not a header name".into(),
        ),
        (
            with("address_header = \"x forwarded\""),
            "address_header is not a header name".into(),
        ),
        (
            with("jwks_refetch = \"00:00:00\""),
            "jwks_refetch must be above zero".into(),
        ),
        (
            with("jwks_retry = \"00:00:00.9999999\""),
            "jwks_retry must be at least 1 second".into(),
        ),
        (
            with("jwks_refetch = \"01:00:00\""),
            "jwks_refetch must be shorter than jwks_max_age".into(),
        ),
        (
            with("jwks_retry = \"00:07:30\""),
            "jwks_retry must be shorter than an eighth of jwks_max_age".into(),
        ),
        (
            LEAST.replace("= 100", "= 0"),
            "rate_limit.requests_per_second must be above zero".into(),
        ),
        (
            format!("{LEAST}[rate_limit.clients]\nbilling = 0\n"),
            "rate_limit.clients.billing must be above zero".into(),
        ),
        (
            format!("{LEAST}[rate_limit.clients]\n\"\" = 1\n"),
            "rate_limit.clients has a client id that is empty or longer than 255 bytes".into(),
        ),
        (
            format!("{LEAST}[rate_limit.clients]\n{long} = 1\n"),
            "rate_limit.clients has a client id that is empty or longer than 255 bytes".into(),
        ),
    ] {
        assert_eq!(problems(&text), [expected], "{text}");
    }
}

#[test]
fn the_edges_of_each_rule_load() {
    let longest = "c".repeat(255);
    for text in [
        LEAST.replace("https://issuer.test", "http://localhost:8080"),
        with("jwks_url = \"http://127.0.0.1/jwks\""),
        with("clock_skew = \"00:05:00\""),
        with("clock_skew = \"00:00:00\""),
        with("jwks_retry = \"00:00:01\""),
        with("jwks_refetch = \"00:59:59\"\njwks_retry = \"00:07:29\""),
        format!("{LEAST}[rate_limit.clients]\n{longest} = 1\n"),
        with(
            "refused.count_interval = \"00:00:00.0000001\"\nrefused.addresses = 1\nrefused.events = 1\ndepth_limit = 1\nrequest_wait = \"00:00:00.0000001\"\nstop_wait = \"00:00:00.0000001\"",
        ),
    ] {
        assert_eq!(problems(&text), Vec::<String>::new(), "{text}");
    }
}

#[test]
fn every_problem_is_reported_at_once() {
    assert_eq!(
        Settings::from_toml("clock_skew = \"1\"\njwks_max_age = \"00:00:00\""),
        Err(Problems(
            [
                "issuer is missing or empty",
                "audience is missing or empty",
                "clock_skew is not a duration in the form [d.]hh:mm:ss[.fffffff]",
                "jwks_max_age must be above zero",
                "jwks_refetch must be shorter than jwks_max_age",
                "jwks_retry must be shorter than an eighth of jwks_max_age",
                "rate_limit.requests_per_second must be above zero",
                "events_file is missing or empty",
                "refused.events_file is missing or empty",
            ]
            .map(String::from)
            .to_vec()
        ))
    );
    let listed = Problems(vec!["one".into(), "two".into()]);
    assert_eq!(listed.to_string(), "- one\n- two\n");
}

#[test]
fn a_file_that_cannot_be_read_says_where() {
    for (text, start, part) in [
        (
            with("colour = 1"),
            "line 1, colour: ",
            "unknown field `colour`",
        ),
        (
            format!("{LEAST}burst = 1\n"),
            "line 8, burst: ",
            "unknown field `burst`",
        ),
        (
            with("\naudience_of = 1"),
            "line 2, audience_of: ",
            "unknown field",
        ),
        (
            with("clock_skew = 00:00:30"),
            "line 1, clock_skew: ",
            "invalid type",
        ),
        (
            LEAST.replace("= 100", "= -1"),
            "line 7, requests_per_second: ",
            "-1",
        ),
        (with("[[["), "line 1: ", ""),
    ] {
        let found = problems(&text);
        assert_eq!(found.len(), 1, "{text}");
        assert!(
            found
                .iter()
                .all(|problem| problem.starts_with(start) && problem.contains(part)),
            "{found:?}"
        );
    }
}

#[test]
fn an_issuer_with_more_than_an_address_is_refused() {
    let barred = "issuer must have no user info, query or fragment";
    for issuer in [
        "https://user@issuer.test",
        "https://:password@issuer.test",
        "https://issuer.test?query",
        "https://issuer.test#fragment",
    ] {
        let text = LEAST.replace("https://issuer.test", issuer);
        assert_eq!(problems(&text), [barred], "{issuer}");
    }
    let text = LEAST.replace("https://issuer.test", "http://user@issuer.test");
    let insecure = "issuer must be an https address, or one on this machine";
    assert_eq!(problems(&text), [insecure, barred]);
}
