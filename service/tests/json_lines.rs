mod common;
mod written;

use std::{
    io::{self, Write},
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
        mpsc,
    },
};

use common::{
    TestResult, WAIT, about_bob, checked, checkers, error, fact, identity, not_member, question,
    received_at, request, resource, set, source, world,
};
use serde_json::{Value, json};
use sungma_check::{
    CheckError, Decision, Identity, NamedSubject, Question, Reason, Revision, Subject, Verdict,
};
use sungma_check_service::{
    Answer, Checked, Filtered, RequestRecord,
    eventing::{Envelope, Event, EventStore, JsonLines, Payload, ReachableStore},
};
use time::{Duration, OffsetDateTime};
use written::Written;

fn event(filter: Filtered, result: Option<Checked>) -> Event<RequestRecord> {
    let request = request(
        "billing",
        Question {
            floor: Some(Revision(9)),
            ..about_bob()
        },
    );
    Event {
        envelope: Envelope {
            id: "event-1".into(),
            event_type: RequestRecord::TYPE,
            schema_version: RequestRecord::SCHEMA_VERSION,
            source: Arc::new(source()),
            sequence: 42,
            recorded_at: received_at() + Duration::milliseconds(250),
            trace_id: request.trace_id,
        },
        data: RequestRecord {
            request,
            filter,
            result,
        },
    }
}

fn let_through() -> Filtered {
    checked(member(Vec::new()))
}

async fn written(event: &Event<RequestRecord>) -> Result<Value, Box<dyn std::error::Error>> {
    let written = Written::default();
    JsonLines::new(written.clone())?.record(event).await?;
    let lines = written.lines();
    assert_eq!(lines.len(), 1);
    Ok(serde_json::from_str(lines.first().ok_or("no line")?)?)
}

fn member(grounds: Vec<sungma_check::Fact>) -> Checked {
    Ok(Decision {
        revision: Revision(u64::MAX),
        verdict: Verdict::Member(grounds),
        reason: None,
    })
}

#[tokio::test]
async fn an_event_has_this_shape() -> TestResult {
    let checker = checkers("file/viewer@1");
    let filter = checked(member(vec![fact(checker, identity("billing"))]));
    let Subject::Identity(billing) = identity("billing") else {
        return Err("not an identity".into());
    };
    let expected = json!({
        "id": "event-1",
        "type": "sungma.check.request",
        "schema_version": 1,
        "source": {
            "service": "sungma-check-service",
            "version": env!("CARGO_PKG_VERSION"),
            "node": "node-1",
            "process": "process-1",
            "run": "id-1",
        },
        "sequence": 42,
        "time": "2027-01-01T00:00:00.25Z",
        "trace_id": "4bf92f3577b34da6a3ce929d0e0e4736",
        "data": {
            "request": {
                "id": "request-1",
                "received_at": "2027-01-01T00:00:00Z",
                "caller": { "identity": "billing", "client_id": "billing-client" },
                "question": {
                    "set": { "namespace": "file", "id": "x", "relation": "viewer" },
                    "subject": { "identity": "bob" },
                    "floor": "9",
                },
            },
            "filter": {
                "outcome": "member",
                "revision": "18446744073709551615",
                "grounds": [{
                    "set": {
                        "namespace": checker.resource.namespace.0,
                        "id": checker.resource.id.0.to_string(),
                        "relation": checker.relation.0,
                    },
                    "subject": { "identity": billing.0 },
                }],
                "epoch": "1",
            },
            "result": { "outcome": "not_member", "revision": "10", "reason": null },
        },
    });
    let found = written(&event(filter, Some(Ok(not_member(10))))).await?;
    assert_eq!(found, expected);
    Ok(())
}

async fn part(
    filter: Filtered,
    result: Option<Checked>,
    pointer: &str,
) -> Result<Value, Box<dyn std::error::Error>> {
    let found = written(&event(filter, result)).await?;
    Ok(found.pointer(pointer).ok_or("nothing there")?.clone())
}

#[tokio::test]
async fn each_outcome_has_this_shape() -> TestResult {
    for (filter, revision, cause) in [
        (Filtered::NotLive(Revision(10)), Some("10"), "not_live"),
        (
            Filtered::Unread(error(Some(10), Reason::FailedRead)),
            Some("10"),
            "failed_read",
        ),
        (
            Filtered::Unread(error(Some(10), Reason::BadData)),
            Some("10"),
            "bad_data",
        ),
        (
            Filtered::Unread(error(None, Reason::FailedRead)),
            None,
            "failed_read",
        ),
    ] {
        let found = part(filter.clone(), None, "/data/filter").await?;
        let expected = json!({ "outcome": "unasked", "revision": revision, "cause": cause });
        assert_eq!(found, expected);
        assert_eq!(part(filter, None, "/data/result").await?, Value::Null);
    }

    let undefined = Some(Ok(Decision {
        reason: Some(Reason::NotDefined),
        ..not_member(10)
    }));
    let found = part(let_through(), undefined, "/data/result").await?;
    let expected = json!({ "outcome": "not_member", "revision": "10", "reason": "not_defined" });
    assert_eq!(found, expected);

    let error = CheckError {
        revision: None,
        reasons: vec![
            Reason::FailedRead,
            Reason::BadData,
            Reason::TokenAhead,
            Reason::Limit,
            Reason::Contradictory,
        ],
    };
    let expected = json!({
        "outcome": "error",
        "revision": null,
        "reasons": ["failed_read", "bad_data", "floor_ahead", "limit", "contradictory"],
        "retry": true,
    });
    assert_eq!(
        part(let_through(), Some(Err(error)), "/data/result").await?,
        expected
    );
    Ok(())
}

#[tokio::test]
async fn only_the_filters_outcome_names_an_epoch() -> TestResult {
    for result in [
        member(Vec::new()),
        Ok(not_member(10)),
        Err(error(Some(10), Reason::FailedRead)),
    ] {
        let mut of_question = part(let_through(), Some(result.clone()), "/data/result").await?;
        let of_filter = part(checked(result), None, "/data/filter").await?;
        assert_eq!(of_question.get("epoch"), None);
        let fields = of_question.as_object_mut().ok_or("not an object")?;
        fields.insert("epoch".into(), json!("1"));
        assert_eq!(of_filter, of_question);
    }
    Ok(())
}

#[tokio::test]
async fn each_kind_of_subject_has_this_shape() -> TestResult {
    let named = question("team", "eng", "member", "bob").set;
    let subjects = [
        (
            NamedSubject::Identity(Identity::new("team:eng#member\n\"")),
            json!({ "identity": "team:eng#member\n\"" }),
        ),
        (
            NamedSubject::ResourceMember(named.resource.clone()),
            json!({ "resource_member": { "namespace": "team", "id": "eng" } }),
        ),
        (
            NamedSubject::Subjectset(named),
            json!({ "subjectset": { "namespace": "team", "id": "eng", "relation": "member" } }),
        ),
    ];
    for (subject, expected) in subjects {
        let mut event = event(let_through(), None);
        event.data.request.question.subject = subject;
        let found = written(&event).await?;
        assert_eq!(
            found.pointer("/data/request/question/subject"),
            Some(&expected)
        );
    }

    let team = set("team", "eng", "member");
    let (namespace, id) = (team.resource.namespace.0, team.resource.id.0.to_string());
    let grounds = [
        (
            Subject::Subjectset(team),
            json!({ "subjectset": { "namespace": namespace, "id": id, "relation": team.relation.0 } }),
        ),
        (
            Subject::ResourceMember(resource("team", "eng")),
            json!({ "resource_member": { "namespace": namespace, "id": id } }),
        ),
    ];
    for (subject, expected) in grounds {
        let result = Some(member(vec![fact(team, subject)]));
        let found = part(let_through(), result, "/data/result/grounds/0/subject").await?;
        assert_eq!(found, expected);
    }
    Ok(())
}

#[tokio::test]
async fn a_floor_that_was_not_given_is_null() -> TestResult {
    let mut event = event(let_through(), None);
    event.data.request.question.floor = None;
    let found = written(&event).await?;
    assert_eq!(
        found.pointer("/data/request/question/floor"),
        Some(&Value::Null)
    );
    Ok(())
}

#[tokio::test]
async fn each_event_is_one_line() -> TestResult {
    let written = Written::default();
    let lines = JsonLines::new(written.clone())?;
    for _ in 0..3 {
        lines
            .record(&event(let_through(), Some(Ok(not_member(10)))))
            .await?;
    }
    let lines = written.lines();
    assert_eq!(lines.len(), 3);
    for line in &lines {
        serde_json::from_str::<Value>(line)?;
    }
    Ok(())
}

#[tokio::test]
async fn a_time_that_has_no_text_is_not_recorded() -> TestResult {
    let written = Written::default();
    let lines = JsonLines::new(written.clone())?;
    let mut event = event(let_through(), None);
    event.envelope.recorded_at = OffsetDateTime::UNIX_EPOCH - Duration::days(800_000);
    assert!(lines.record(&event).await.is_err());
    assert!(written.lines().is_empty());
    Ok(())
}

struct CutShort {
    written: Written,
    failures: u32,
}

impl Write for CutShort {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if self.failures == 0 {
            return self.written.write(bytes);
        }
        if bytes.len() > 20 {
            return self.written.write(bytes.get(..20).unwrap_or_default());
        }
        self.failures -= 1;
        Err(io::Error::other("full"))
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[tokio::test]
async fn a_line_cut_short_is_not_recorded_and_does_not_spoil_the_next() -> TestResult {
    let written = Written::default();
    let writer = CutShort {
        written: written.clone(),
        failures: 1,
    };
    let lines = JsonLines::new(writer)?;
    let failed = lines.record(&event(let_through(), None)).await;
    let text = failed.err().ok_or("recorded")?.to_string();
    assert_eq!(text, "the event was not recorded: full");
    lines.record(&event(let_through(), None)).await?;
    lines.record(&event(let_through(), None)).await?;
    let lines = written.lines();
    assert_eq!(lines.len(), 3);
    for line in lines.iter().skip(1) {
        serde_json::from_str::<Value>(line)?;
    }
    Ok(())
}

#[derive(Default)]
struct FlushFails {
    written: Written,
    asked: Arc<AtomicUsize>,
    at: usize,
}

impl Write for FlushFails {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.written.write(bytes)
    }

    fn flush(&mut self) -> io::Result<()> {
        if self.asked.fetch_add(1, Ordering::Relaxed) + 1 == self.at {
            return Err(io::Error::other("full"));
        }
        Ok(())
    }
}

#[tokio::test]
async fn a_failed_flush_is_not_recorded_and_leaves_no_empty_line() -> TestResult {
    let written = Written::default();
    let lines = JsonLines::new(FlushFails {
        written: written.clone(),
        at: 1,
        ..FlushFails::default()
    })?;
    assert!(lines.record(&event(let_through(), None)).await.is_err());
    lines.record(&event(let_through(), None)).await?;
    let lines = written.lines();
    assert_eq!(lines.len(), 2);
    for line in &lines {
        serde_json::from_str::<Value>(line)?;
    }
    Ok(())
}

struct Stuck {
    release: mpsc::Receiver<()>,
    written: Written,
}

impl Write for Stuck {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.release.recv().map_err(io::Error::other)?;
        self.written.write(bytes)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[tokio::test(start_paused = true)]
async fn a_writer_that_is_stuck_holds_up_no_request_for_longer() -> TestResult {
    let (release, stuck) = mpsc::channel();
    let written = Written::default();
    let writer = Stuck {
        release: stuck,
        written: written.clone(),
    };
    let world = world()?.write(2, checkers("file/viewer@1"), identity("billing"));
    let service = world.serve(JsonLines::new(writer)?);
    let asked = request("billing", about_bob());
    let answered = service.answer(asked).await;
    assert_eq!(answered, Answer::Unavailable);
    assert!(written.lines().is_empty());
    release.send(())?;
    Ok(())
}

#[tokio::test]
async fn it_is_reached_by_a_flush_that_records_nothing() -> TestResult {
    let written = Written::default();
    let lines = JsonLines::new(FlushFails {
        written: written.clone(),
        at: 1,
        ..FlushFails::default()
    })?;
    let failed = lines.reach().await.map_err(|error| error.0);
    assert_eq!(failed, Err("full".into()));
    assert_eq!(lines.reach().await, Ok(()));
    assert!(written.lines().is_empty());
    Ok(())
}

#[tokio::test]
async fn reaching_it_flushes_only_at_first_and_after_a_failure() -> TestResult {
    let asked = Arc::new(AtomicUsize::new(0));
    let flushes = || asked.load(Ordering::Relaxed);
    let lines = JsonLines::new(FlushFails {
        asked: Arc::clone(&asked),
        at: 3,
        ..FlushFails::default()
    })?;
    let event = event(let_through(), None);
    lines.reach().await?;
    lines.reach().await?;
    assert_eq!(flushes(), 1);
    lines.record(&event).await?;
    lines.reach().await?;
    assert_eq!(flushes(), 2);
    assert!(lines.record(&event).await.is_err());
    lines.reach().await?;
    lines.reach().await?;
    assert_eq!(flushes(), 4);
    Ok(())
}

#[tokio::test(start_paused = true)]
async fn a_writer_that_is_stuck_is_not_reached() -> TestResult {
    let (release, stuck) = mpsc::channel();
    let lines = JsonLines::new(Stuck {
        release: stuck,
        written: Written::default(),
    })?;
    let recorded = event(let_through(), None);
    let waited = tokio::time::timeout(WAIT, async {
        tokio::select! {
            biased;
            recorded = lines.record(&recorded) => recorded.is_ok(),
            reached = lines.reach() => reached.is_ok(),
        }
    })
    .await;
    assert!(waited.is_err());
    release.send(())?;
    Ok(())
}
