mod common;
mod issuer;
mod written;

use std::{
    fs,
    io::{self, Write},
    net::SocketAddr,
    path::PathBuf,
    sync::{
        Arc,
        atomic::{AtomicBool, AtomicUsize, Ordering},
    },
    time::Duration,
};

use common::{Head, Names, World, files as world, set};
use issuer::{AUDIENCE, FakeKeys, ISSUER, ManualClock, Signer};
use serde_json::json;
use sungma_check::{HeadReader, ReadError, Revision, Subject};
use sungma_check_service::{
    Clock, Opened, Store, eventing::JsonLines, log_filter, open, serve, server::Listen,
    settings::Settings,
};
use time::OffsetDateTime;
use tokio::{
    io::{AsyncReadExt, AsyncWriteExt},
    net::{TcpListener, TcpStream},
    sync::{oneshot, watch},
    task::JoinHandle,
    time::timeout,
};
use tracing::Level;
use written::{Directory, TestResult, Written, at, count, lines};

const DEADLINE: Duration = Duration::from_secs(10);
const SET: &str = "file:x#viewer";

#[derive(Clone)]
struct Gated {
    head: Head,
    closed: Arc<AtomicBool>,
    entered: Arc<watch::Sender<usize>>,
    open: Arc<watch::Sender<bool>>,
}

impl HeadReader for Gated {
    async fn head(&self) -> Result<Revision, ReadError> {
        if self.closed.load(Ordering::SeqCst) {
            self.entered.send_modify(|entered| *entered += 1);
            drop(self.open.subscribe().wait_for(|open| *open).await);
        }
        self.head.head().await
    }
}

#[derive(Clone, Default)]
struct Armed {
    clock: ManualClock,
    armed: Arc<AtomicBool>,
}

impl Clock for Armed {
    fn now(&self) -> OffsetDateTime {
        assert!(!self.armed.load(Ordering::SeqCst), "sent-panic-text");
        self.clock.now()
    }
}

struct Failing;

impl Write for Failing {
    fn write(&mut self, _: &[u8]) -> io::Result<usize> {
        Err(io::ErrorKind::StorageFull.into())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

struct Refusing {
    listener: TcpListener,
    failed: AtomicUsize,
}

impl Listen for Refusing {
    async fn accept(&self) -> io::Result<(TcpStream, SocketAddr)> {
        let kinds = [io::ErrorKind::ConnectionAborted, io::ErrorKind::OutOfMemory];
        match kinds.get(self.failed.fetch_add(1, Ordering::SeqCst)) {
            Some(kind) => Err((*kind).into()),
            None => self.listener.accept().await,
        }
    }
}

struct Files {
    events: PathBuf,
    refused: PathBuf,
}

impl Files {
    fn new(name: &str) -> TestResult<Self> {
        let directory = Directory::new(&format!("serving-{name}"))?;
        Ok(Self {
            events: directory.file("events.jsonl"),
            refused: directory.file("refused.jsonl"),
        })
    }

    fn settings(&self, more: &str) -> TestResult<Settings> {
        let text = format!(
            "issuer = \"{ISSUER}\"\naudience = \"{AUDIENCE}\"\nlisten = \"127.0.0.1:0\"\n\
             events_file = '{}'\nrefused.events_file = '{}'\n\
             rate_limit.requests_per_second = 100\nrate_limit.clients.alice-client = 1\n{more}\n",
            self.events.display(),
            self.refused.display()
        );
        Ok(Settings::from_toml(&text)?)
    }
}

struct Running {
    address: SocketAddr,
    health: Option<SocketAddr>,
    stop: oneshot::Sender<()>,
    served: JoinHandle<Result<(), &'static str>>,
    signer: Signer,
}

impl Running {
    fn check(&self, caller: &str, more_headers: &str) -> TestResult<String> {
        let body = json!({ "set": SET, "subject_token": self.signer.token("bob")? }).to_string();
        Ok(format!(
            "POST /check HTTP/1.1\r\nhost: check\r\nauthorization: Bearer {}\r\n\
             content-type: application/json\r\ncontent-length: {}\r\n{more_headers}\r\n{body}",
            self.signer.token(caller)?,
            body.len()
        ))
    }

    async fn ask(&self, caller: &str) -> TestResult<String> {
        let request = self.check(caller, "connection: close\r\n")?;
        exchange(self.address, request.as_bytes()).await
    }

    async fn stop(self) -> TestResult {
        let _ = self.stop.send(());
        Ok(timeout(DEADLINE, self.served).await???)
    }
}

async fn start_with<H, C, L>(
    settings: Settings,
    store: Store<H, Names, World>,
    clock: C,
    wrap: impl FnOnce(Opened) -> Opened<L>,
) -> TestResult<Running>
where
    H: HeadReader + Clone + Send + Sync + 'static,
    C: Clock + Clone + Send + Sync + 'static,
    L: Listen,
{
    let opened = wrap(open(&settings).await?);
    let (address, health) = (opened.address, opened.health_address);
    let signer = Signer::new("k1")?;
    let keys = FakeKeys::new(&[&signer]);
    let (stop, stopped) = oneshot::channel::<()>();
    let served = tokio::spawn(async move {
        let stopped = async {
            let _ = stopped.await;
        };
        serve(&settings, store, opened, keys, clock, stopped).await
    });
    Ok(Running {
        address,
        health,
        stop,
        served,
        signer,
    })
}

async fn start(files: &Files, more: &str) -> TestResult<Running> {
    let store = world()?.store();
    let settings = files.settings(more)?;
    start_with(settings, store, ManualClock::default(), |opened| opened).await
}

async fn connect(address: SocketAddr, sent: &[u8]) -> TestResult<TcpStream> {
    let mut stream = TcpStream::connect(address).await?;
    stream.write_all(sent).await?;
    Ok(stream)
}

async fn to_the_end(mut stream: TcpStream) -> TestResult<String> {
    let mut reply = Vec::new();
    timeout(DEADLINE, stream.read_to_end(&mut reply)).await??;
    Ok(String::from_utf8_lossy(&reply).into_owned())
}

async fn exchange(address: SocketAddr, sent: &[u8]) -> TestResult<String> {
    to_the_end(connect(address, sent).await?).await
}

fn get(path: &str, more: &str) -> Vec<u8> {
    format!("GET {path} HTTP/1.1\r\nhost: check\r\n{more}\r\n").into_bytes()
}

fn status(reply: &str) -> &str {
    reply.split_whitespace().nth(1).unwrap_or("")
}

#[tokio::test]
async fn health_and_checks_share_an_address_and_the_peer_is_in_the_event() -> TestResult {
    let paths = Files::new("peer")?;
    let running = start(&paths, "").await?;
    assert!(running.health.is_none());
    let alive = get("/health/liveness", "connection: close\r\n");
    assert_eq!(status(&exchange(running.address, &alive).await?), "200");
    let ready = get("/health/readiness", "connection: close\r\n");
    assert_eq!(status(&exchange(running.address, &ready).await?), "200");
    let reply = running.ask("billing").await?;
    assert_eq!(status(&reply), "200");
    assert!(reply.contains("\"verdict\":\"member\""), "{reply}");
    let unknown = b"POST /check HTTP/1.1\r\nhost: check\r\nconnection: close\r\n\r\n";
    assert_eq!(status(&exchange(running.address, unknown).await?), "401");
    running.stop().await?;
    let refused = lines(&paths.refused)?;
    assert_eq!(at(&refused, "/0/data/request/address"), "127.0.0.1");
    assert_eq!(
        at(&lines(&paths.events)?, "/0/type"),
        "sungma.check.request"
    );
    Ok(())
}

#[tokio::test]
async fn an_event_starts_on_a_line_of_its_own_in_a_file_that_is_there() -> TestResult {
    for (name, held, kept) in [
        ("fragment", "{\"cut", "{\"cut\n"),
        ("ended", "{\"kept\":true}\n", "{\"kept\":true}\n"),
        ("empty", "", ""),
    ] {
        let paths = Files::new(name)?;
        fs::write(&paths.events, held)?;
        let running = start(&paths, "").await?;
        assert_eq!(status(&running.ask("billing").await?), "200");
        running.stop().await?;
        let text = fs::read_to_string(&paths.events)?;
        let added = text.strip_prefix(kept).ok_or_else(|| text.clone())?;
        assert!(added.starts_with('{') && added.ends_with("}\n"), "{text}");
        assert_eq!(added.lines().count(), 1, "{text}");
    }
    Ok(())
}

#[tokio::test]
async fn health_can_have_an_address_of_its_own() -> TestResult {
    let paths = Files::new("health")?;
    let running = start(&paths, "health_listen = \"127.0.0.1:0\"").await?;
    let health = running.health.ok_or("no health address")?;
    assert_ne!(health, running.address);
    let alive = get("/health/liveness", "connection: close\r\n");
    assert_eq!(status(&exchange(health, &alive).await?), "200");
    assert_eq!(status(&exchange(running.address, &alive).await?), "404");
    let request = running.check("billing", "connection: close\r\n")?;
    assert_eq!(status(&exchange(health, request.as_bytes()).await?), "404");
    running.stop().await
}

#[tokio::test]
async fn a_stop_waits_for_the_requests_in_flight_and_records_the_counts() -> TestResult {
    let paths = Files::new("in-flight")?;
    let world = world()?;
    let store = world.store();
    let closed = Arc::new(AtomicBool::new(false));
    let entered = Arc::new(watch::Sender::new(0));
    let open_gate = Arc::new(watch::Sender::new(false));
    let store = Store {
        head: Gated {
            head: store.head,
            closed: Arc::clone(&closed),
            entered: Arc::clone(&entered),
            open: Arc::clone(&open_gate),
        },
        names: store.names,
        factory: store.factory,
    };
    let settings = paths.settings("")?;
    let running = start_with(settings, store, ManualClock::default(), |opened| opened).await?;
    assert_eq!(status(&running.ask("alice").await?), "403");
    assert_eq!(status(&running.ask("alice").await?), "429");

    let mut idle = connect(running.address, &get("/health/liveness", "")).await?;
    let mut first = [0; 1];
    idle.read_exact(&mut first).await?;

    closed.store(true, Ordering::SeqCst);
    let request = running.check("billing", "connection: close\r\n")?;
    let staying = connect(running.address, request.as_bytes()).await?;
    let going = connect(running.address, request.as_bytes()).await?;
    let mut waiting = entered.subscribe();
    timeout(DEADLINE, waiting.wait_for(|entered| *entered == 2)).await??;
    drop(going);

    let Running { stop, served, .. } = running;
    let _ = stop.send(());
    to_the_end(idle).await?;
    assert!(!served.is_finished());
    open_gate.send_replace(true);
    let reply = to_the_end(staying).await?;
    assert_eq!(status(&reply), "200", "{reply}");
    timeout(DEADLINE, served).await???;

    let events = lines(&paths.events)?;
    let members = count(&events, "/data/result/outcome", "member");
    assert_eq!(members, 2);
    let counts = lines(&paths.refused)?;
    assert_eq!(at(&counts, "/0/type"), "sungma.check.refused_counts");
    assert_eq!(at(&counts, "/0/data/rate_limited/0/count"), 1);
    Ok(())
}

#[tokio::test]
async fn a_stop_waits_no_longer_than_it_is_told_to() -> TestResult {
    let (logs, _guard) = Written::capture();
    let paths = Files::new("stop-wait")?;
    let running = start(&paths, "stop_wait = \"00:00:00.2\"").await?;
    let stalled = connect(running.address, b"POST /check HTTP/1.1\r\n").await?;
    let head = format!(
        "POST /check HTTP/1.1\r\nhost: check\r\nauthorization: Bearer {}\r\n\
         content-length: 9\r\n\r\n",
        running.signer.token("billing")?
    );
    let mut asking = connect(running.address, head.as_bytes()).await?;
    asking.write_all(b"{").await?;
    assert_eq!(status(&running.ask("billing").await?), "200");
    running.stop().await?;
    drop((stalled, asking));
    let messages = logs.messages()?;
    assert!(
        messages.contains(&"requests were still in flight when the wait for them ended".into()),
        "{messages:?}"
    );
    Ok(())
}

#[tokio::test]
async fn a_head_or_a_body_that_is_too_slow_is_given_up_on() -> TestResult {
    let paths = Files::new("slow")?;
    let running = start(&paths, "request_wait = \"00:00:00.2\"").await?;
    let reply = exchange(running.address, b"POST /check HTTP/1.1\r\nhost: ch").await?;
    assert_eq!(reply, "");
    let head = format!(
        "POST /check HTTP/1.1\r\nhost: check\r\nauthorization: Bearer {}\r\n\
         content-type: application/json\r\ncontent-length: 100\r\nconnection: close\r\n\r\n{{",
        running.signer.token("billing")?
    );
    let reply = exchange(running.address, head.as_bytes()).await?;
    assert_eq!(status(&reply), "400", "{reply}");
    assert!(reply.contains("the body could not be read"), "{reply}");
    running.stop().await?;
    let events = lines(&paths.events)?;
    assert_eq!(at(&events, "/0/data/cause"), "malformed_request");
    Ok(())
}

#[tokio::test]
async fn a_body_that_comes_in_time_is_waited_for() -> TestResult {
    let paths = Files::new("waited")?;
    let running = start(&paths, "").await?;
    let request = running.check("billing", "expect: 100-continue\r\nconnection: close\r\n")?;
    let (head, body) = request.split_once("\r\n\r\n").ok_or("no body")?;
    let mut stream = connect(running.address, format!("{head}\r\n\r\n").as_bytes()).await?;
    let mut told = [0; 25];
    timeout(DEADLINE, stream.read_exact(&mut told)).await??;
    assert_eq!(&told, b"HTTP/1.1 100 Continue\r\n\r\n");
    stream.write_all(body.as_bytes()).await?;
    let reply = to_the_end(stream).await?;
    assert_eq!(status(&reply), "200", "{reply}");
    running.stop().await
}

#[tokio::test]
async fn a_head_past_what_the_server_holds_is_turned_away() -> TestResult {
    let paths = Files::new("head")?;
    let running = start(&paths, "").await?;
    let start_of = "POST /check HTTP/1.1\r\nx-long: ";
    let head = format!("{start_of}{}", "a".repeat(16 * 1024 - start_of.len()));
    let reply = exchange(running.address, head.as_bytes()).await?;
    assert_eq!(status(&reply), "431", "{reply}");
    let shorter = format!(
        "{start_of}{}\r\nconnection: close\r\n\r\n",
        "a".repeat(15 * 1024)
    );
    let reply = exchange(running.address, shorter.as_bytes()).await?;
    assert_eq!(status(&reply), "401", "{reply}");
    running.stop().await?;
    assert!(lines(&paths.refused)?.pointer("/1").is_none());
    Ok(())
}

#[tokio::test]
async fn an_event_that_cannot_be_written_gives_unavailable() -> TestResult {
    let paths = Files::new("unwritten")?;
    let events = JsonLines::new(Failing)?;
    let settings = paths.settings("")?;
    let running = start_with(
        settings,
        world()?.store(),
        ManualClock::default(),
        |opened| Opened { events, ..opened },
    )
    .await?;
    let reply = running.ask("billing").await?;
    assert_eq!(status(&reply), "503", "{reply}");
    assert!(reply.contains("\"code\":\"unavailable\""), "{reply}");
    running.stop().await
}

#[tokio::test]
async fn the_depth_limit_is_the_one_set() -> TestResult {
    let nested = |id| Subject::Subjectset(set("file", id, "viewer"));
    let world = world()?
        .retire(4, set("file", "x", "viewer"), common::identity("bob"))
        .write(4, set("file", "x", "viewer"), nested("y"))
        .write(4, set("file", "y", "viewer"), nested("z"))
        .write(4, set("file", "z", "viewer"), common::identity("bob"));
    for (name, more, expected) in [("shallow", "depth_limit = 1", "500"), ("deep", "", "200")] {
        let paths = Files::new(name)?;
        let settings = paths.settings(more)?;
        let clock = ManualClock::default();
        let running = start_with(settings, world.store(), clock, |opened| opened).await?;
        let reply = running.ask("billing").await?;
        assert_eq!(status(&reply), expected, "{reply}");
        running.stop().await?;
    }
    Ok(())
}

#[tokio::test]
async fn the_longest_wait_a_file_can_give_serves() -> TestResult {
    let paths = Files::new("longest")?;
    let running = start(&paths, "request_wait = \"200000000000000.00:00:00\"").await?;
    assert_eq!(status(&running.ask("billing").await?), "200");
    running.stop().await
}

#[tokio::test]
async fn an_accept_that_fails_does_not_end_the_service() -> TestResult {
    let (logs, _guard) = Written::capture();
    let paths = Files::new("accept")?;
    let settings = paths.settings("")?;
    let running = start_with(
        settings,
        world()?.store(),
        ManualClock::default(),
        |opened| Opened {
            events: opened.events,
            refused_events: opened.refused_events,
            check: Refusing {
                listener: opened.check,
                failed: AtomicUsize::new(0),
            },
            health: None,
            address: opened.address,
            health_address: None,
        },
    )
    .await?;
    assert_eq!(status(&running.ask("billing").await?), "200");
    running.stop().await?;
    let failures = logs
        .messages()?
        .into_iter()
        .filter(|message| message == "a connection could not be accepted")
        .count();
    assert_eq!(failures, 1);
    Ok(())
}

#[tokio::test]
async fn a_long_task_that_panics_stops_the_service() -> TestResult {
    let (logs, _guard) = Written::capture();
    let paths = Files::new("task")?;
    let settings = paths.settings("refused.count_interval = \"00:00:00.01\"")?;
    let clock = Armed::default();
    let running = start_with(settings, world()?.store(), clock.clone(), |opened| opened).await?;
    assert_eq!(status(&running.ask("billing").await?), "200");
    clock.armed.store(true, Ordering::SeqCst);
    let ended = timeout(DEADLINE, running.served).await??;
    assert_eq!(ended, Err("counting the refused requests"));
    drop(running.stop);
    let messages = logs.messages()?;
    assert!(messages.contains(&"a task of the service ended, so the service stops".into()));
    assert!(!logs.text().contains("sent-panic-text"), "{}", logs.text());
    Ok(())
}

#[test]
fn only_the_service_is_logged_below_a_warning() {
    let filter = log_filter();
    for (target, level, logged) in [
        ("sungma_check_service::log", Level::INFO, true),
        ("sungma_check_service::log", Level::DEBUG, false),
        ("tokio", Level::WARN, true),
        ("tokio", Level::INFO, false),
        ("hyper::proto", Level::ERROR, false),
        ("hyper_util::client", Level::ERROR, false),
        ("reqwest::connect", Level::ERROR, false),
        ("axum::serve", Level::ERROR, false),
    ] {
        assert_eq!(
            filter.would_enable(target, &level),
            logged,
            "{target} {level}"
        );
    }
}
