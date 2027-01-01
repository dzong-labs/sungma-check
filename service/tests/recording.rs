mod common;

use std::{
    collections::BTreeSet,
    sync::{Arc, Mutex},
};

use common::{
    FakeEvents, Mode, Numbered, TestResult, Ticks, WAIT, World, checkers, held, identity, question,
    recorder, request, set, source, world,
};
use serde::Serialize;
use sungma_check::{
    ReadError, Reason, Revision,
    testkit::{down, garbled},
};
use sungma_check_service::{
    Answer, Answered, Request, RequestRecord,
    eventing::{Event, EventStore, Payload, Recorder, TraceId, Unrecorded},
    origin,
};
use tokio::time::Instant;

fn files() -> Result<World, ReadError> {
    Ok(world()?
        .write(2, checkers("file/viewer@1"), identity("billing"))
        .write(3, set("file", "x", "viewer"), identity("bob")))
}

fn asked(caller: &str) -> Request {
    request(caller, question("file", "x", "viewer", "bob"))
}

#[tokio::test(start_paused = true)]
async fn e27_a_verdict_that_cannot_be_recorded_is_an_error_and_a_refusal_stands() -> TestResult {
    for (mode, why) in [
        (Mode::Fails, "down"),
        (Mode::NeverAnswers, "the wait for it passed"),
        (Mode::RecordsAndNeverAnswers, "the wait for it passed"),
    ] {
        let service = files()?.serve(FakeEvents::new(mode));
        for (caller, answer) in [
            ("billing", Answer::Error { retry: true }),
            ("mallory", Answer::Refused),
        ] {
            let expected = Answered {
                answer,
                failure: None,
                unrecorded: Some(Unrecorded(why.into())),
            };
            let answered = service.answer(asked(caller)).await;
            assert_eq!(answered, expected, "{mode:?}");
        }
    }
    Ok(())
}

#[tokio::test]
async fn an_unrecorded_error_says_to_retry_whatever_it_said() -> TestResult {
    let world = files()?.fail_facts(set("file", "x", "viewer"), garbled());
    for (mode, retry) in [(Mode::Records, false), (Mode::Fails, true)] {
        let service = world.serve(FakeEvents::new(mode));
        let answered = service.answer(asked("billing")).await;
        assert_eq!(answered.answer, Answer::Error { retry });
        let reasons = answered.failure.map(|failure| failure.reasons);
        assert_eq!(reasons, Some(vec![Reason::BadData]));
    }
    Ok(())
}

#[tokio::test]
async fn a_filter_that_fails_says_what_failed() -> TestResult {
    let world = files()?.fail_facts(set("sungma.check", "file/viewer@1", "checker"), down());
    let answered = world
        .serve(FakeEvents::new(Mode::Records))
        .answer(asked("billing"))
        .await;
    assert_eq!(answered.answer, Answer::Error { retry: true });
    let reasons = answered.failure.map(|failure| failure.reasons);
    assert_eq!(reasons, Some(vec![Reason::FailedRead]));
    Ok(())
}

#[tokio::test]
async fn a_refusal_is_no_failure() -> TestResult {
    let service = files()?.serve(FakeEvents::new(Mode::Records));
    let answered = service.answer(asked("mallory")).await;
    let expected = Answered {
        answer: Answer::Refused,
        failure: None,
        unrecorded: None,
    };
    assert_eq!(answered, expected);
    Ok(())
}

#[tokio::test]
async fn a_floor_ahead_of_the_head_says_so() -> TestResult {
    let mut request = asked("billing");
    request.question.floor = Some(Revision(u64::MAX));
    let service = files()?.serve(FakeEvents::new(Mode::Records));
    let answered = service.answer(request).await;
    let reasons = answered.failure.map(|failure| failure.reasons);
    assert_eq!(reasons, Some(vec![Reason::TokenAhead]));
    Ok(())
}

#[tokio::test(start_paused = true)]
async fn the_wait_for_an_event_is_the_one_given() -> TestResult {
    let service = files()?.serve(FakeEvents::new(Mode::NeverAnswers));
    let started = Instant::now();
    service.answer(asked("billing")).await;
    let waited = started.elapsed();
    assert!(waited >= WAIT && waited < WAIT * 2, "{waited:?}");
    Ok(())
}

#[tokio::test(start_paused = true)]
async fn e28_an_event_acknowledged_too_late_stays_and_a_retry_has_its_own() -> TestResult {
    let events = FakeEvents::new(Mode::RecordsAndNeverAnswers);
    let service = files()?.serve(events.clone());
    for _ in 0..2 {
        let answered = service.answer(asked("billing")).await;
        assert_eq!(answered.answer, Answer::Error { retry: true });
    }
    let kept = events.kept();
    let ids: BTreeSet<_> = kept.iter().map(|event| &event.envelope.id).collect();
    assert_eq!(ids.len(), 2);
    assert!(
        kept.iter()
            .all(|event| matches!(&event.data.result, Some(Ok(_))))
    );
    Ok(())
}

#[tokio::test]
async fn an_event_says_where_and_when_it_was_recorded() -> TestResult {
    let events = FakeEvents::default();
    let asked = asked("billing");
    files()?.serve(events.clone()).answer(asked.clone()).await;
    let kept = events.kept();
    let event = kept.first().ok_or("no event")?;
    assert_eq!(*event.envelope.source, source());
    assert_eq!(event.envelope.trace_id, asked.trace_id);
    assert_eq!(event.envelope.sequence, 1);
    assert!(event.envelope.recorded_at > asked.received_at);
    assert_eq!(event.data.request, asked);
    Ok(())
}

#[tokio::test]
async fn numbers_have_no_gaps_when_requests_interleave() -> TestResult {
    let events = FakeEvents::default();
    let world = files()?;
    let failing = Arc::new(world.with_head(Err(down())).serve(FakeEvents::default()));
    let service = Arc::new(world.serve(events.clone()));
    let mut running = Vec::new();
    for turn in 0..60 {
        let caller = if turn % 3 == 0 { "mallory" } else { "billing" };
        let (service, failing) = (Arc::clone(&service), Arc::clone(&failing));
        running.push(tokio::spawn(async move {
            for _ in 0..turn % 4 {
                failing.answer(asked(caller)).await;
            }
            (caller, service.answer(asked(caller)).await.answer)
        }));
    }
    for request in running {
        let (caller, answer) = request.await?;
        let expected = match caller {
            "billing" => Answer::Member(Revision(10)),
            _ => Answer::Refused,
        };
        assert_eq!(answer, expected);
    }
    let kept = events.kept();
    let mut numbers: Vec<_> = kept.iter().map(|event| event.envelope.sequence).collect();
    numbers.sort_unstable();
    assert_eq!(numbers, (1..=60).collect::<Vec<_>>());
    let ids: BTreeSet<_> = kept.iter().map(|event| &event.envelope.id).collect();
    assert_eq!(ids.len(), 60);
    Ok(())
}

#[derive(Clone, Debug, Serialize)]
struct Other;

impl Payload for Other {
    const TYPE: &'static str = "other";
    const SCHEMA_VERSION: u32 = 7;
}

type Seen = (&'static str, u32, u64);

#[derive(Clone, Default)]
struct Both(Arc<Mutex<Vec<Seen>>>);

impl Both {
    fn see<P>(&self, event: &Event<P>) {
        let envelope = &event.envelope;
        let seen = (
            envelope.event_type,
            envelope.schema_version,
            envelope.sequence,
        );
        held(&self.0).push(seen);
    }
}

impl EventStore<Other> for Both {
    async fn record(&self, event: &Event<Other>) -> Result<(), Unrecorded> {
        self.see(event);
        Ok(())
    }
}

impl EventStore<RequestRecord> for Both {
    async fn record(&self, event: &Event<RequestRecord>) -> Result<(), Unrecorded> {
        self.see(event);
        Ok(())
    }
}

#[tokio::test]
async fn events_of_every_type_share_one_run_of_numbers() -> TestResult {
    let events = Both::default();
    let recorder = Arc::new(recorder(events.clone()));
    let service = files()?.serve_with(Arc::clone(&recorder));
    recorder.record(TraceId(1), Other).await?;
    service.answer(asked("billing")).await;
    recorder.record(TraceId(2), Other).await?;
    let expected = [
        ("other", 7, 1),
        ("sungma.check.request", 1, 2),
        ("other", 7, 3),
    ];
    assert_eq!(*held(&events.0), expected);
    Ok(())
}

#[tokio::test]
async fn two_recorders_in_one_process_have_runs_of_their_own() -> TestResult {
    let events = FakeEvents::<Other>::default();
    let ids = Numbered::default();
    for _ in 0..2 {
        let origin = origin("node-1".into(), "process-1".into());
        let recorder = Recorder::new(events.clone(), Ticks::default(), ids.clone(), origin, WAIT);
        recorder.record(TraceId(1), Other).await?;
    }
    let kept = events.kept();
    let sequences: Vec<_> = kept.iter().map(|event| event.envelope.sequence).collect();
    assert_eq!(sequences, [1, 1]);
    let runs: BTreeSet<_> = kept
        .iter()
        .map(|event| &event.envelope.source.run)
        .collect();
    assert_eq!(runs.len(), 2);
    Ok(())
}
