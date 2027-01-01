mod issuer;

use std::{collections::HashMap, future::Future, sync::Arc, time::Duration};

use issuer::{AUDIENCE, ManualClock, Signer, TestResult, claims, with};
use serde_json::{Value, json};
use sungma_check_service::tokens::{
    FetchError, HttpFetcher, JwkSet, KeyFetcher, Settings, Url, Validator,
};
use tokio::{
    io::{AsyncReadExt, AsyncWriteExt},
    net::{TcpListener, TcpStream},
    time::timeout,
};

const DEADLINE: Duration = Duration::from_secs(10);
const DISCOVERY: &str = "/.well-known/openid-configuration";

#[derive(Clone)]
enum Reply {
    Body(u16, Vec<u8>),
    Redirect(String),
    Silence,
    HangUp,
}

fn document(value: &Value) -> Reply {
    Reply::Body(200, value.to_string().into_bytes())
}

fn jwks() -> TestResult<Reply> {
    Ok(document(&json!({ "keys": [Signer::new("k1")?.jwk()] })))
}

async fn answer(mut stream: TcpStream, routes: Arc<HashMap<String, Reply>>) -> std::io::Result<()> {
    let mut head = Vec::new();
    while !head.windows(4).any(|end| end == b"\r\n\r\n") {
        if stream.read_buf(&mut head).await? == 0 {
            return Ok(());
        }
    }
    let head = String::from_utf8_lossy(&head).into_owned();
    let path = head.split_whitespace().nth(1).unwrap_or_default();
    let (status, location, body) = match routes.get(path) {
        Some(Reply::Body(status, body)) => (*status, String::new(), body.clone()),
        Some(Reply::Redirect(to)) => (302, format!("location: {to}\r\n"), Vec::new()),
        Some(Reply::Silence) => return std::future::pending().await,
        Some(Reply::HangUp) => return Ok(()),
        None => (404, String::new(), Vec::new()),
    };
    let head = format!(
        "HTTP/1.1 {status} X\r\n{location}content-length: {}\r\nconnection: close\r\n\r\n",
        body.len()
    );
    stream.write_all(head.as_bytes()).await?;
    stream.write_all(&body).await?;
    stream.shutdown().await
}

async fn serve(
    routes: impl FnOnce(&str) -> TestResult<Vec<(&'static str, Reply)>>,
) -> TestResult<String> {
    let listener = TcpListener::bind("127.0.0.1:0").await?;
    let base = format!("http://{}", listener.local_addr()?);
    let routes: Arc<HashMap<String, Reply>> = Arc::new(
        routes(&base)?
            .into_iter()
            .map(|(path, reply)| (path.to_owned(), reply))
            .collect(),
    );
    tokio::spawn(async move {
        while let Ok((stream, _)) = listener.accept().await {
            tokio::spawn(answer(stream, Arc::clone(&routes)));
        }
    });
    Ok(base)
}

fn discovery(issuer: &str, keys: &str) -> Reply {
    document(&json!({ "issuer": issuer, "jwks_uri": keys }))
}

fn settings(issuer: &str, keys: Option<&str>) -> TestResult<Settings> {
    let mut settings = Settings::new(issuer.into(), AUDIENCE.into());
    settings.jwks_url = keys.map(Url::parse).transpose()?;
    Ok(settings)
}

async fn fetch(settings: &Settings) -> TestResult<Result<JwkSet, FetchError>> {
    let fetcher = HttpFetcher::new(settings)?;
    Ok(timeout(DEADLINE, fetcher.fetch()).await?)
}

async fn kids(settings: &Settings) -> TestResult<Vec<Option<String>>> {
    let set = fetch(settings).await??;
    Ok(set.keys.into_iter().map(|key| key.common.key_id).collect())
}

fn k1() -> Vec<Option<String>> {
    vec![Some("k1".into())]
}

async fn failure(settings: &Settings) -> TestResult<FetchError> {
    match fetch(settings).await? {
        Ok(_) => Err("the fetch succeeded".into()),
        Err(error) => Ok(error),
    }
}

async fn within<T>(test: impl Future<Output = TestResult<T>>) -> TestResult<T> {
    timeout(DEADLINE, test).await?
}

#[tokio::test]
async fn keys_are_found_through_discovery() -> TestResult {
    within(async {
        let base = serve(|base| {
            Ok(vec![
                (DISCOVERY, discovery(base, &format!("{base}/keys"))),
                ("/keys", jwks()?),
            ])
        })
        .await?;
        assert_eq!(kids(&settings(&base, None)?).await?, k1());
        let slashed = settings(&format!("{base}/"), None)?;
        assert_eq!(failure(&slashed).await?, FetchError::OtherIssuer);
        Ok(())
    })
    .await
}

#[tokio::test]
async fn a_set_address_of_the_keys_skips_discovery() -> TestResult {
    within(async {
        let base = serve(|_| Ok(vec![("/keys", jwks()?)])).await?;
        let settings = settings("https://issuer.test", Some(&format!("{base}/keys")))?;
        assert_eq!(kids(&settings).await?, k1());
        Ok(())
    })
    .await
}

#[tokio::test]
async fn the_discovery_document_is_checked() -> TestResult {
    within(async {
        let cases = [
            (
                discovery("https://other.test", "http://127.0.0.1/keys"),
                FetchError::OtherIssuer,
            ),
            (document(&json!({})), FetchError::Unreadable),
        ];
        for (reply, told) in cases {
            let base = serve(|_| Ok(vec![(DISCOVERY, reply)])).await?;
            assert_eq!(failure(&settings(&base, None)?).await?, told);
        }
        for keys in ["https://keys.test/jwks", "not a url"] {
            let base = serve(|base| Ok(vec![(DISCOVERY, discovery(base, keys))])).await?;
            let told = failure(&settings(&base, None)?).await?;
            assert_eq!(told, FetchError::KeysAddress, "{keys}");
        }
        assert_eq!(
            failure(&settings("not a url", None)?).await?,
            FetchError::KeysAddress
        );
        Ok(())
    })
    .await
}

#[tokio::test]
async fn keys_are_fetched_over_https_unless_the_issuer_is_local() -> TestResult {
    within(async {
        for settings in [
            settings("https://issuer.test", Some("http://issuer.test/keys"))?,
            settings("http://issuer.test", None)?,
            settings("http://127.0.0.1.issuer.test", None)?,
        ] {
            assert_eq!(failure(&settings).await?, FetchError::Insecure);
        }
        let base =
            serve(|base| Ok(vec![(DISCOVERY, discovery(base, "http://keys.test/keys"))])).await?;
        let told = failure(&settings(&base, None)?).await?;
        assert_eq!(told, FetchError::Insecure);
        Ok(())
    })
    .await
}

#[tokio::test]
async fn a_response_may_be_as_large_as_the_limit() -> TestResult {
    within(async {
        let Reply::Body(status, mut body) = jwks()? else {
            return Err("the keys are a body".into());
        };
        body.resize(256 * 1024, b' ');
        let base = serve(|_| Ok(vec![("/keys", Reply::Body(status, body))])).await?;
        let settings = settings(&base, Some(&format!("{base}/keys")))?;
        assert_eq!(kids(&settings).await?, k1());
        Ok(())
    })
    .await
}

#[tokio::test]
async fn a_bad_response_is_a_failure() -> TestResult {
    within(async {
        let cases = [
            (Reply::Body(500, Vec::new()), FetchError::Status(500)),
            (
                Reply::Body(200, b"not JSON".to_vec()),
                FetchError::Unreadable,
            ),
            (
                Reply::Body(200, vec![b' '; 256 * 1024 + 1]),
                FetchError::TooLarge,
            ),
            (Reply::HangUp, FetchError::Unreachable),
        ];
        for (reply, told) in cases {
            let base = serve(|_| Ok(vec![("/keys", reply)])).await?;
            let settings = settings(&base, Some(&format!("{base}/keys")))?;
            assert_eq!(failure(&settings).await?, told);
        }
        Ok(())
    })
    .await
}

#[tokio::test]
async fn a_redirect_stays_on_the_origin() -> TestResult {
    within(async {
        let base = serve(|base| {
            let port = base.rsplit(':').next().unwrap_or_default();
            Ok(vec![
                ("/moved", Reply::Redirect("/keys".into())),
                ("/keys", jwks()?),
                (
                    "/host",
                    Reply::Redirect(format!("http://localhost:{port}/keys")),
                ),
                (
                    "/scheme",
                    Reply::Redirect(format!("https://127.0.0.1:{port}/keys")),
                ),
                ("/loop", Reply::Redirect("/loop".into())),
            ])
        })
        .await?;
        let at = |path: &str| settings(&base, Some(&format!("{base}{path}")));
        assert_eq!(kids(&at("/moved")?).await?, k1());
        for path in ["/host", "/scheme", "/loop"] {
            assert_eq!(failure(&at(path)?).await?, FetchError::Redirect, "{path}");
        }
        Ok(())
    })
    .await
}

#[tokio::test]
async fn a_fetch_gives_up_after_its_timeout() -> TestResult {
    within(async {
        let base = serve(|_| Ok(vec![("/keys", Reply::Silence)])).await?;
        let mut settings = settings(&base, Some(&format!("{base}/keys")))?;
        settings.jwks_timeout = Duration::from_millis(200);
        assert_eq!(failure(&settings).await?, FetchError::TimedOut);
        Ok(())
    })
    .await
}

#[tokio::test]
async fn a_token_is_validated_with_keys_fetched_over_http() -> TestResult {
    within(async {
        let signer = Signer::new("k1")?;
        let keys = document(&json!({ "keys": [signer.jwk()] }));
        let base = serve(|base| {
            Ok(vec![
                (DISCOVERY, discovery(base, &format!("{base}/keys"))),
                ("/keys", keys),
            ])
        })
        .await?;
        let settings = settings(&base, None)?;
        let fetcher = HttpFetcher::new(&settings)?;
        let validator = Validator::new(settings, fetcher, ManualClock::default());
        let token = signer.sign(&with(claims(), json!({ "iss": base }))?)?;
        let named = validator.validate(Some(&token)).await?;
        assert_eq!(named.identity.as_str(), "alice");
        Ok(())
    })
    .await
}
