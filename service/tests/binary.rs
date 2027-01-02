mod issuer;
mod written;

use std::{
    fs,
    io::{self, BufRead, BufReader, Read, Write},
    net::{SocketAddr, TcpListener, TcpStream},
    path::{Path, PathBuf},
    process::{Child, ChildStdout, Command, ExitStatus, Stdio},
    sync::{
        Arc,
        mpsc::{Receiver, Sender, channel},
    },
    thread::{self, JoinHandle},
    time::Duration,
};

use issuer::{AUDIENCE, Signer, claims, with};
use serde_json::{Value, json};
use written::{Directory, TestResult, at, lines};

const BINARY: &str = env!("CARGO_BIN_EXE_sungma-check");
const DEADLINE: Duration = Duration::from_secs(8);
const FAR: u64 = 4_102_444_800;

#[cfg_attr(not(unix), allow(dead_code))]
struct Issuer {
    address: String,
    signer: Arc<Signer>,
    later: Signer,
    held: Receiver<()>,
    release: Sender<()>,
}

fn read_head(stream: &mut TcpStream) -> io::Result<()> {
    let mut head = Vec::new();
    let mut byte = [0];
    while !head.ends_with(b"\r\n\r\n") && stream.read(&mut byte)? > 0 {
        head.extend_from_slice(&byte);
    }
    Ok(())
}

impl Issuer {
    fn start() -> TestResult<Self> {
        let listener = TcpListener::bind("127.0.0.1:0")?;
        let address = format!("http://{}", listener.local_addr()?);
        let signer = Arc::new(Signer::new("k1")?);
        let later = Signer::new("k2")?;
        let first = json!({ "keys": [signer.jwk()] }).to_string();
        let both = json!({ "keys": [signer.jwk(), later.jwk()] }).to_string();
        let (holding, held) = channel();
        let (release, released) = channel();
        thread::spawn(move || {
            for (fetch, stream) in listener.incoming().enumerate() {
                let Ok(mut stream) = stream else { return };
                if read_head(&mut stream).is_err() {
                    continue;
                }
                let body = if fetch == 0 {
                    &first
                } else {
                    let _ = holding.send(());
                    let _ = released.recv();
                    &both
                };
                let reply = format!(
                    "HTTP/1.1 200 OK\r\ncontent-length: {}\r\nconnection: close\r\n\r\n{body}",
                    body.len()
                );
                let _ = stream.write_all(reply.as_bytes());
            }
        });
        Ok(Self {
            address,
            signer,
            later,
            held,
            release,
        })
    }

    fn token_of(&self, signer: &Signer, sub: &str) -> TestResult<String> {
        let changes = json!({
            "iss": self.address,
            "sub": sub,
            "client_id": format!("{sub}-client"),
            "exp": FAR,
            "nbf": null,
        });
        signer.sign(&with(claims(), changes)?)
    }

    fn token(&self, sub: &str) -> TestResult<String> {
        self.token_of(&self.signer, sub)
    }
}

fn settings_in(
    directory: &Directory,
    issuer: &str,
    events: &Path,
    more: &str,
) -> TestResult<PathBuf> {
    let path = directory.file("check.toml");
    let text = format!(
        "issuer = \"{issuer}\"\naudience = \"{AUDIENCE}\"\njwks_url = \"{issuer}/keys\"\n\
         events_file = '{}'\nrefused.events_file = '{}'\n{more}\n\
         [rate_limit]\nrequests_per_second = 100000\nclients = {{ alice-client = 1 }}\n",
        events.display(),
        directory.file("refused.jsonl").display(),
    );
    fs::write(&path, text)?;
    Ok(path)
}

fn ended(child: &mut Child) -> TestResult<ExitStatus> {
    let mut waited = Duration::ZERO;
    let step = Duration::from_millis(10);
    loop {
        if let Some(status) = child.try_wait()? {
            return Ok(status);
        }
        if waited >= DEADLINE {
            child.kill()?;
            return Err("the process did not end".into());
        }
        thread::sleep(step);
        waited += step;
    }
}

fn command(arguments: &[&Path]) -> Command {
    let mut command = Command::new(BINARY);
    command.args(arguments);
    for proxy in ["HTTP_PROXY", "HTTPS_PROXY", "ALL_PROXY"] {
        command.env_remove(proxy);
        command.env_remove(proxy.to_lowercase());
    }
    command.stdout(Stdio::piped()).stderr(Stdio::piped());
    command
}

struct Service {
    child: Child,
    lines: Receiver<String>,
    output: Vec<String>,
    errors: Option<JoinHandle<String>>,
    resume: Sender<()>,
    address: SocketAddr,
}

impl Drop for Service {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn forward(output: ChildStdout, lines: &Sender<String>, paused: Option<&Receiver<()>>) {
    for line in BufReader::new(output).lines() {
        let Ok(line) = line else { return };
        let listening = line.contains("the service is listening");
        if lines.send(line).is_err() {
            return;
        }
        if let Some(resume) = paused.filter(|_| listening) {
            let _ = resume.recv();
        }
    }
}

impl Service {
    fn start(settings: &Path) -> TestResult<Self> {
        Self::start_in(settings, None, false)
    }

    fn start_in(settings: &Path, directory: Option<&Path>, unread: bool) -> TestResult<Self> {
        let mut command = command(&[settings]);
        if let Some(directory) = directory {
            command.current_dir(directory);
        }
        let mut child = command.spawn()?;
        let output = child.stdout.take().ok_or("no standard output")?;
        let mut errors = child.stderr.take().ok_or("no standard error")?;
        let (sender, lines) = channel();
        let (resume, resumed) = channel();
        thread::spawn(move || forward(output, &sender, unread.then_some(&resumed)));
        let errors = thread::spawn(move || {
            let mut text = String::new();
            let _ = errors.read_to_string(&mut text);
            text
        });
        let mut service = Self {
            child,
            lines,
            output: Vec::new(),
            errors: Some(errors),
            resume,
            address: SocketAddr::from(([127, 0, 0, 1], 0)),
        };
        let listening = service.line_with("the service is listening")?;
        let address = listening
            .split(['"', ' ', '='])
            .find_map(|part| part.parse().ok())
            .ok_or("no address")?;
        service.address = address;
        Ok(service)
    }

    fn line_with(&mut self, part: &str) -> TestResult<String> {
        loop {
            let line = self.lines.recv_timeout(DEADLINE)?;
            self.output.push(line.clone());
            if line.contains(part) {
                return Ok(line);
            }
        }
    }

    fn send(&self, request: &str) -> TestResult<TcpStream> {
        let mut stream = TcpStream::connect(self.address)?;
        stream.set_read_timeout(Some(DEADLINE))?;
        stream.write_all(request.as_bytes())?;
        Ok(stream)
    }

    fn exchange(&self, request: &str) -> TestResult<(u16, Value)> {
        reply(self.send(request)?)
    }

    fn wait(&mut self) -> TestResult<(ExitStatus, String)> {
        let _ = self.resume.send(());
        let status = ended(&mut self.child)?;
        self.output.extend(self.lines.iter());
        let errors = self.errors.take().ok_or("already waited")?;
        let errors = errors.join().map_err(|_| "the reader panicked")?;
        Ok((status, errors))
    }

    #[cfg(unix)]
    fn signal(&self, signal: &str) -> TestResult {
        let sent = Command::new("sh")
            .args(["-c", &format!("kill -{signal} {}", self.child.id())])
            .status()?;
        assert!(sent.success());
        Ok(())
    }

    fn end(&mut self) -> TestResult<String> {
        #[cfg(unix)]
        {
            self.signal("TERM")?;
            let (status, errors) = self.wait()?;
            assert_eq!(status.code(), Some(0), "{errors}");
            Ok(errors)
        }
        #[cfg(not(unix))]
        {
            self.child.kill()?;
            Ok(self.wait()?.1)
        }
    }
}

fn reply(mut stream: TcpStream) -> TestResult<(u16, Value)> {
    let mut text = String::new();
    stream.read_to_string(&mut text)?;
    let status = text.split_whitespace().nth(1).ok_or("no status")?.parse()?;
    let (_, body) = text.split_once("\r\n\r\n").ok_or("no body")?;
    Ok((status, serde_json::from_str(body).unwrap_or(Value::Null)))
}

fn check(caller: &str, subject: &str) -> String {
    let body = json!({ "set": "file:x#viewer", "subject_token": subject }).to_string();
    format!(
        "POST /check HTTP/1.1\r\nhost: check\r\nauthorization: Bearer {caller}\r\n\
         content-type: application/json\r\ncontent-length: {}\r\nconnection: close\r\n\r\n{body}",
        body.len()
    )
}

fn node() -> String {
    let name = fs::read_to_string("/proc/sys/kernel/hostname")
        .ok()
        .or_else(|| std::env::var("COMPUTERNAME").ok());
    name.map_or_else(|| "unknown".into(), |name| name.trim().to_owned())
}

#[test]
fn it_answers_over_http_from_a_file_of_settings() -> TestResult {
    let issuer = Issuer::start()?;
    let directory = Directory::new("binary-answers")?;
    let events = directory.file("events.jsonl");
    fs::write(&events, "{\"kept\":true}\n")?;
    let settings = settings_in(
        &directory,
        &issuer.address,
        &events,
        "listen = \"127.0.0.1:0\"",
    )?;
    let mut service = Service::start(&settings)?;
    let billing = issuer.token("billing")?;
    let tokens = [
        billing.clone(),
        issuer.token("bob")?,
        issuer.token("carol")?,
    ];
    for (subject, verdict) in tokens[1..].iter().zip(["member", "not_member"]) {
        let (status, body) = service.exchange(&check(&billing, subject))?;
        assert_eq!(status, 200, "{body}");
        assert_eq!(at(&body, "/verdict"), verdict);
    }
    let bad = format!("{billing}sent-tail");
    assert_eq!(service.exchange(&check(&bad, &billing))?.0, 401);
    let child = service.child.id().to_string();
    let errors = service.end()?;
    assert_eq!(errors, "");

    let recorded = lines(&events)?;
    assert!(recorded.pointer("/3").is_none());
    assert_eq!(at(&recorded, "/0"), &json!({ "kept": true }));
    let [first, second] = [at(&recorded, "/1"), at(&recorded, "/2")];
    assert_eq!(at(first, "/data/result/outcome"), "member");
    assert_eq!(at(second, "/data/result/outcome"), "not_member");
    assert_eq!(at(first, "/source/node"), &json!(node()));
    assert_eq!(at(first, "/source/process"), &json!(child));
    assert_ne!(at(first, "/id"), at(second, "/id"));
    assert_ne!(
        at(first, "/data/request/id"),
        at(second, "/data/request/id")
    );
    let time = at(first, "/time").as_str();
    assert!(time.is_some_and(|time| time.ends_with('Z')));
    let refused = lines(&directory.file("refused.jsonl"))?;
    assert_eq!(at(&refused, "/0/data/request/address"), "127.0.0.1");
    assert_ne!(at(&refused, "/0/source/run"), at(first, "/source/run"));

    let logs = service.output.join("\n");
    for line in &service.output {
        let entry: Value = serde_json::from_str(line)?;
        let level = at(&entry, "/level").is_string();
        assert!(level && at(&entry, "/message").is_string(), "{line}");
    }
    assert!(logs.contains("the service started"), "{logs}");
    let written = [logs, fs::read_to_string(&events)?, refused.to_string()];
    for token in tokens.iter().chain([&bad]) {
        for part in token.split('.').skip(1) {
            assert!(written.iter().all(|text| !text.contains(part)));
        }
    }
    let logs = written.first().ok_or("no logs")?;
    assert!(["bob", "carol"].iter().all(|name| !logs.contains(name)));
    Ok(())
}

#[test]
fn its_logs_can_be_text() -> TestResult {
    let directory = Directory::new("binary-text")?;
    let settings = settings_in(
        &directory,
        "http://127.0.0.1:9",
        &directory.file("events.jsonl"),
        "listen = \"127.0.0.1:0\"\nlog_format = \"text\"",
    )?;
    let mut service = Service::start(&settings)?;
    service.line_with("a fetch of the signing keys failed")?;
    assert!(service.end()?.is_empty());
    for line in &service.output {
        assert!(serde_json::from_str::<Value>(line).is_err(), "{line}");
        assert!(!line.contains('\u{1b}'), "{line}");
    }
    assert!(service.output.iter().any(|line| line.contains("INFO")));
    Ok(())
}

fn fails(arguments: &[&Path], code: i32) -> TestResult<String> {
    let mut child = command(arguments).spawn()?;
    let mut output = child.stdout.take().ok_or("no standard output")?;
    let mut errors = child.stderr.take().ok_or("no standard error")?;
    let reading = thread::spawn(move || {
        let (mut written, mut said) = (String::new(), String::new());
        let _ = output.read_to_string(&mut written);
        let _ = errors.read_to_string(&mut said);
        (written, said)
    });
    let status = ended(&mut child)?;
    let (written, said) = reading.join().map_err(|_| "the reader panicked")?;
    assert_eq!(status.code(), Some(code), "{said}");
    assert_eq!(written, "");
    Ok(said)
}

fn says(said: &str, start: &str) {
    assert!(said.starts_with(start), "{said}");
}

#[test]
fn a_start_that_fails_says_why() -> TestResult {
    let directory = Directory::new("binary-fails")?;
    let events = directory.file("events.jsonl");
    let issuer = "https://issuer.test";
    let usage = "usage: sungma-check <settings file>";
    says(&fails(&[], 2)?, usage);
    says(&fails(&[&events, &events], 2)?, usage);

    let missing = directory.file("missing.toml");
    let said = fails(&[&missing], 1)?;
    says(
        &said,
        &format!("sungma-check: cannot read {}: ", missing.display()),
    );

    let settings = settings_in(&directory, issuer, &events, "depth_limit = 0\ncolour = 1")?;
    let said = fails(&[&settings], 1)?;
    says(
        &said,
        &format!("sungma-check: {} is not valid:\n- ", settings.display()),
    );
    assert!(said.contains("unknown field `colour`"), "{said}");
    let settings = settings_in(&directory, issuer, &events, "depth_limit = 0")?;
    let said = fails(&[&settings], 1)?;
    assert!(
        said.contains("\n- depth_limit must be above zero\n"),
        "{said}"
    );

    let nowhere = directory.file("none").join("events.jsonl");
    let settings = settings_in(&directory, issuer, &nowhere, "")?;
    let said = fails(&[&settings], 1)?;
    says(
        &said,
        &format!(
            "sungma-check: cannot open events_file {} to read and append: ",
            nowhere.display()
        ),
    );

    fs::create_dir_all(directory.file("refused.jsonl"))?;
    let settings = settings_in(&directory, issuer, &events, "")?;
    let said = fails(&[&settings], 1)?;
    says(&said, "sungma-check: cannot open refused.events_file ");
    fs::remove_dir(directory.file("refused.jsonl"))?;

    fs::create_dir_all(directory.file("inner"))?;
    let same = directory.file("inner").join("..").join("refused.jsonl");
    let settings = settings_in(&directory, issuer, &same, "")?;
    let said = fails(&[&settings], 1)?;
    says(
        &said,
        "sungma-check: refused.events_file must not be the same file as events_file",
    );

    let taken = TcpListener::bind("127.0.0.1:0")?;
    let address = taken.local_addr()?;
    for (name, more) in [
        ("listen", format!("listen = \"{address}\"")),
        (
            "health_listen",
            format!("listen = \"127.0.0.1:0\"\nhealth_listen = \"{address}\""),
        ),
    ] {
        let settings = settings_in(&directory, issuer, &events, &more)?;
        let said = fails(&[&settings], 1)?;
        says(
            &said,
            &format!("sungma-check: cannot listen on {name} {address}: "),
        );
    }
    Ok(())
}

#[test]
fn event_files_are_found_from_where_it_starts() -> TestResult {
    let directory = Directory::new("binary-relative")?;
    let settings = directory.file("check.toml");
    fs::write(
        &settings,
        "issuer = \"http://127.0.0.1:9\"\naudience = \"check\"\nlisten = \"127.0.0.1:0\"\n\
         events_file = \"events.jsonl\"\nrefused.events_file = \"refused.jsonl\"\n\
         rate_limit.requests_per_second = 1\n",
    )?;
    let mut service = Service::start_in(&settings, Some(&directory.0), false)?;
    service.end()?;
    assert!(directory.file("events.jsonl").is_file());
    assert!(directory.file("refused.jsonl").is_file());
    Ok(())
}

#[cfg(unix)]
mod on_unix {
    use super::*;
    use written::count;

    fn stops_with_a_request_in_flight(signal: &str, caller_gone: bool) -> TestResult {
        let issuer = Issuer::start()?;
        let directory = Directory::new(&format!("binary-{signal}"))?;
        let events = directory.file("events.jsonl");
        let more = "listen = \"127.0.0.1:0\"\njwks_refetch = \"00:00:00.0000001\"\n\
                    refused.count_interval = \"01:00:00\"";
        let settings = settings_in(&directory, &issuer.address, &events, more)?;
        let mut service = Service::start(&settings)?;
        let (billing, bob) = (issuer.token("billing")?, issuer.token("bob")?);
        assert_eq!(service.exchange(&check(&billing, &bob))?.0, 200);
        let alice = issuer.token("alice")?;
        let over = (0..50).find_map(|_| {
            let replied = service.exchange(&check(&alice, &bob));
            replied.ok().filter(|(status, _)| *status == 429)
        });
        assert!(over.is_some());

        let later = issuer.token_of(&issuer.later, "billing")?;
        let stream = service.send(&check(&later, &bob))?;
        issuer.held.recv_timeout(DEADLINE)?;
        let staying = (!caller_gone).then_some(stream);
        service.signal(signal)?;
        service.line_with("the service is stopping")?;
        assert!(service.child.try_wait()?.is_none());
        issuer.release.send(())?;
        if let Some(staying) = staying {
            let (status, body) = reply(staying)?;
            assert_eq!((status, at(&body, "/verdict")), (200, &json!("member")));
        }
        let (status, errors) = service.wait()?;
        assert_eq!(status.code(), Some(0), "{errors}");
        assert!(
            service
                .output
                .iter()
                .any(|line| line.contains("the service stopped"))
        );

        let events = lines(&events)?;
        let members = count(&events, "/data/result/outcome", "member");
        assert_eq!(members, 2);
        let refused = lines(&directory.file("refused.jsonl"))?;
        assert_eq!(at(&refused, "/0/type"), "sungma.check.refused_counts");
        Ok(())
    }

    #[test]
    fn sigterm_waits_for_a_request_in_flight() -> TestResult {
        stops_with_a_request_in_flight("TERM", false)
    }

    #[test]
    fn sigint_waits_for_a_request_whose_caller_has_gone() -> TestResult {
        stops_with_a_request_in_flight("INT", true)
    }

    #[test]
    fn an_event_that_does_not_reach_the_disk_gives_unavailable() -> TestResult {
        for (name, device) in [("full", "/dev/full"), ("null", "/dev/null")] {
            let issuer = Issuer::start()?;
            let (billing, bob) = (issuer.token("billing")?, issuer.token("bob")?);
            let directory = Directory::new(&format!("binary-{name}"))?;
            let settings = settings_in(
                &directory,
                &issuer.address,
                Path::new(device),
                "listen = \"127.0.0.1:0\"",
            )?;
            let mut service = Service::start(&settings)?;
            let (status, body) = service.exchange(&check(&billing, &bob))?;
            assert_eq!(
                (status, at(&body, "/code")),
                (503, &json!("unavailable")),
                "{device}"
            );
            service.end()?;
        }
        Ok(())
    }

    const PIPE: usize = 64 * 1024;
    const READ_BUFFER: usize = 8 * 1024;
    const SMALLEST_ENTRY: usize = 200;

    #[test]
    fn a_standard_output_that_is_stuck_holds_up_no_check() -> TestResult {
        let issuer = Issuer::start()?;
        let (billing, bob) = (issuer.token("billing")?, issuer.token("bob")?);
        let directory = Directory::new("binary-stuck")?;
        let settings = settings_in(
            &directory,
            &issuer.address,
            Path::new("/dev/full"),
            "listen = \"127.0.0.1:0\"",
        )?;
        let mut service = Service::start_in(&settings, None, true)?;
        for _ in 0..(PIPE + READ_BUFFER) / SMALLEST_ENTRY + 1 {
            assert_eq!(service.exchange(&check(&billing, &bob))?.0, 503);
        }
        service.end()?;
        let failed: Vec<&String> = service
            .output
            .iter()
            .filter(|line| line.contains("a request failed"))
            .collect();
        assert!(!failed.is_empty());
        assert!(failed.iter().all(|line| line.len() >= SMALLEST_ENTRY));
        Ok(())
    }
}
