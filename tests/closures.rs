mod common;

use std::{
    future::{self, Future},
    pin::{Pin, pin},
    sync::{
        Arc, Mutex, PoisonError,
        atomic::{AtomicU64, Ordering},
    },
    task::{Context, Poll, Waker},
    thread,
};

use common::{
    BANNED, EDITOR, FILE, MEMBER, OWNER, TEAM, TestResult, VIEWER, any_error, computed, declare,
    down, excl, file, garbled, id, identity, set,
};
use proptest::prelude::*;
use sungma_check::{
    CheckResult, Closures, DepthLimit, Event, EventId, EventStore, Fact, HeadReader, Identity,
    ProcessId, Question, ReadError, ReaderFactory, Reason, Recording, Revision, Subject,
    Subjectset, Verdict,
    testkit::{Expr, History, Keeping, MemoryEventStore, MemoryReader, spin_on},
};

const PROCESS: ProcessId = ProcessId(7);

struct Yield(u32);

impl Future for Yield {
    type Output = ();

    fn poll(mut self: Pin<&mut Self>, context: &mut Context<'_>) -> Poll<()> {
        if self.0 == 0 {
            return Poll::Ready(());
        }
        self.0 -= 1;
        context.waker().wake_by_ref();
        Poll::Pending
    }
}

struct Head(Result<Revision, ReadError>);

impl HeadReader for Head {
    async fn head(&self) -> Result<Revision, ReadError> {
        self.0.clone()
    }
}

#[derive(Clone, Default)]
struct Views {
    history: History,
    fact_errors: Vec<(Subjectset, ReadError)>,
    created: Arc<Mutex<Vec<Revision>>>,
}

impl ReaderFactory for Views {
    type Relations = MemoryReader;
    type Facts = MemoryReader;

    fn readers(&self, revision: Revision) -> (MemoryReader, MemoryReader) {
        self.created
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(revision);
        let mut view = MemoryReader::new(&self.history, revision);
        for (subjectset, error) in &self.fact_errors {
            view = view.fail_facts(subjectset, error.clone());
        }
        (view.clone(), view)
    }
}

type Ids = Box<dyn Fn() -> EventId + Send + Sync>;
type Started<E> = Closures<Head, Views, E, Ids>;

fn start_at<E: EventStore + Sync>(
    reply: Result<Revision, ReadError>,
    views: Views,
    events: E,
    limit: u32,
) -> Started<E> {
    let issued = AtomicU64::new(100);
    let ids: Ids = Box::new(move || EventId(u128::from(issued.fetch_add(1, Ordering::Relaxed))));
    Closures::new(PROCESS, Head(reply), views, events, ids, DepthLimit(limit))
}

fn start<E: EventStore + Sync>(head: u64, views: Views, events: E) -> Started<E> {
    start_at(Ok(Revision(head)), views, events, 100)
}

fn name(subject: &str) -> Identity {
    Identity::new(subject)
}

fn question(subjectset: &Subjectset, subject: &str) -> Question {
    Question {
        set: subjectset.clone(),
        subject: identity(subject),
        floor: None,
    }
}

fn write(history: History, at: u64, subjectset: &Subjectset, subject: &str) -> History {
    history.write(Revision(at), subjectset, &identity(subject))
}

fn rules() -> Result<History, ReadError> {
    let without_banned = excl(Expr::This, computed(BANNED));
    let mut history = declare(History::default(), 1, id(FILE, VIEWER), &without_banned)?;
    for relation in [BANNED, EDITOR, OWNER] {
        history = declare(history, 1, id(FILE, relation), &Expr::This)?;
    }
    declare(history, 1, id(TEAM, MEMBER), &Expr::This)
}

fn contradictory(history: History) -> History {
    let viewer = file(VIEWER);
    let history = write(history, 3, &viewer, "alice");
    history.write(Revision(3), &file(BANNED), &Subject::Subjectset(viewer))
}

fn views(history: History) -> Views {
    Views {
        history,
        ..Views::default()
    }
}

fn ask<E: EventStore + Sync>(
    closures: &Started<E>,
    subjectset: &Subjectset,
    subject: &str,
) -> CheckResult {
    spin_on(closures.probe(name("service"), question(subjectset, subject)))
}

fn only(events: &MemoryEventStore) -> Option<Event> {
    match events.events().as_slice() {
        [event] => Some(event.clone()),
        _ => None,
    }
}

fn told(event: Option<Event>) -> Option<(CheckResult, Option<Revision>, Vec<Reason>)> {
    event.map(|event| (event.result, event.revision, event.reasons))
}

const RETRY: CheckResult = CheckResult::Error { retry: true };
const NO_RETRY: CheckResult = CheckResult::Error { retry: false };

#[test]
fn a_member_is_recorded_with_its_grounds() -> TestResult {
    let events = MemoryEventStore::default();
    let history = write(rules()?, 3, &file(VIEWER), "alice");
    let factory = views(history);
    let closures = start(10, factory.clone(), events.clone());
    let asked = Question {
        floor: Some(Revision(10)),
        ..question(&file(VIEWER), "alice")
    };
    let reply = spin_on(closures.probe(name("service"), asked.clone()));
    assert_eq!(reply, CheckResult::Member(Revision(10)));
    let expected = Event {
        id: EventId(100),
        process: PROCESS,
        number: 0,
        caller: name("service"),
        question: asked,
        result: reply,
        revision: Some(Revision(10)),
        grounds: vec![Fact {
            set: file(VIEWER),
            subject: identity("alice"),
        }],
        reasons: Vec::new(),
    };
    assert_eq!(events.events(), [expected]);
    let made = factory.created.lock().map(|made| made.clone());
    assert!(made.is_ok_and(|made| made == [Revision(10)]));
    Ok(())
}

#[test]
fn not_member_has_no_grounds_and_no_reasons() -> TestResult {
    let events = MemoryEventStore::default();
    let closures = start(10, views(rules()?), events.clone());
    let reply = ask(&closures, &file(VIEWER), "bob");
    assert_eq!(reply, CheckResult::NotMember(Revision(10)));
    let event = only(&events);
    assert!(event.as_ref().is_some_and(|event| event.grounds.is_empty()));
    assert_eq!(told(event), Some((reply, Some(Revision(10)), vec![])));
    Ok(())
}

#[test]
fn with_no_revision_nothing_is_evaluated_and_the_event_says_why() {
    let cases = [
        (
            Ok(Revision(10)),
            RETRY,
            Some(Revision(10)),
            Reason::TokenAhead,
        ),
        (Err(down()), RETRY, None, Reason::FailedRead),
        (Err(garbled()), NO_RETRY, None, Reason::BadData),
    ];
    for (head, reply, revision, reason) in cases {
        let events = MemoryEventStore::default();
        let factory = Views::default();
        let closures = start_at(head, factory.clone(), events.clone(), 100);
        let asked = Question {
            floor: Some(Revision(11)),
            ..question(&file(VIEWER), "alice")
        };
        assert_eq!(spin_on(closures.probe(name("service"), asked)), reply);
        assert_eq!(told(only(&events)), Some((reply, revision, vec![reason])));
        assert!(factory.created.lock().is_ok_and(|made| made.is_empty()));
    }
}

#[test]
fn e27_the_event_store_is_down() -> TestResult {
    let events = MemoryEventStore::default().keeping(Keeping::Down);
    let history = write(rules()?, 3, &file(VIEWER), "alice");
    let closures = start(10, views(history), events.clone());
    for subject in ["alice", "bob"] {
        assert_eq!(ask(&closures, &file(VIEWER), subject), RETRY);
    }
    assert!(events.events().is_empty());
    Ok(())
}

#[test]
fn e27_an_error_that_cannot_be_recorded_says_to_retry() -> TestResult {
    let history = contradictory(rules()?);
    let closures = start(
        10,
        views(history),
        MemoryEventStore::default().keeping(Keeping::Down),
    );
    assert_eq!(ask(&closures, &file(VIEWER), "alice"), RETRY);
    let unread = start_at(
        Err(garbled()),
        Views::default(),
        MemoryEventStore::default().keeping(Keeping::Down),
        100,
    );
    assert_eq!(ask(&unread, &file(VIEWER), "alice"), RETRY);
    Ok(())
}

struct Stalls(MemoryEventStore);

impl EventStore for Stalls {
    async fn record(&self, event: Event) -> Recording {
        self.0.record(event).await;
        future::pending().await
    }
}

#[test]
fn e28_recorded_not_returned() -> TestResult {
    let history = write(rules()?, 3, &file(VIEWER), "alice");
    let events = MemoryEventStore::default().keeping(Keeping::Unacknowledged);
    let closures = start(10, views(history.clone()), events.clone());
    for _ in 0..2 {
        assert_eq!(ask(&closures, &file(VIEWER), "alice"), RETRY);
    }
    let kept: Vec<_> = events
        .events()
        .into_iter()
        .map(|event| (event.id, event.number, event.result))
        .collect();
    let member = CheckResult::Member(Revision(10));
    assert_eq!(kept, [(EventId(100), 0, member), (EventId(101), 1, member)]);

    let stopped = MemoryEventStore::default();
    let closures = start(10, views(history), Stalls(stopped.clone()));
    {
        let request = closures.probe(name("service"), question(&file(VIEWER), "alice"));
        let mut request = pin!(request);
        let mut context = Context::from_waker(Waker::noop());
        assert!(request.as_mut().poll(&mut context).is_pending());
    }
    assert_eq!(only(&stopped).map(|event| event.result), Some(member));
    Ok(())
}

#[test]
fn an_error_holds_what_the_evaluation_met() -> TestResult {
    let events = MemoryEventStore::default();
    let mut factory = views(write(rules()?, 3, &file(VIEWER), "alice"));
    factory.fact_errors.push((file(BANNED), down()));
    let closures = start(10, factory, events.clone());
    assert_eq!(ask(&closures, &file(VIEWER), "alice"), RETRY);
    assert_eq!(
        told(only(&events)),
        Some((RETRY, Some(Revision(10)), vec![Reason::FailedRead]))
    );
    Ok(())
}

#[test]
fn a_contradictory_subject_says_not_to_retry() -> TestResult {
    let events = MemoryEventStore::default();
    let closures = start(10, views(contradictory(rules()?)), events.clone());
    assert_eq!(ask(&closures, &file(VIEWER), "alice"), NO_RETRY);
    assert_eq!(
        told(only(&events)),
        Some((NO_RETRY, Some(Revision(10)), vec![Reason::Contradictory]))
    );
    Ok(())
}

#[test]
fn a_passed_limit_is_a_reason() -> TestResult {
    let events = MemoryEventStore::default();
    let history = rules()?.write(Revision(3), &file(VIEWER), &Subject::Subjectset(team()));
    let closures = start_at(Ok(Revision(10)), views(history), events.clone(), 0);
    assert_eq!(ask(&closures, &file(VIEWER), "alice"), NO_RETRY);
    assert_eq!(
        told(only(&events)),
        Some((NO_RETRY, Some(Revision(10)), vec![Reason::Limit]))
    );
    Ok(())
}

struct Slow {
    store: MemoryEventStore,
    records: AtomicU64,
}

impl EventStore for Slow {
    async fn record(&self, event: Event) -> Recording {
        let waits = self.records.fetch_add(1, Ordering::Relaxed);
        Yield(u32::try_from(waits * 7 % 5).unwrap_or(0)).await;
        self.store.record(event).await
    }
}

#[test]
fn numbers_have_no_gaps_when_requests_interleave() -> TestResult {
    let events = MemoryEventStore::default();
    let slow = Slow {
        store: events.clone(),
        records: AtomicU64::new(0),
    };
    let closures = start(10, views(rules()?), slow);
    let subjects: Vec<String> = (0..20).map(|n| format!("subject{n}")).collect();
    let mut requests: Vec<_> = subjects
        .iter()
        .map(|subject| {
            let asked = question(&file(VIEWER), subject);
            Some(Box::pin(closures.probe(name("service"), asked)))
        })
        .collect();
    let mut context = Context::from_waker(Waker::noop());
    while requests.iter().any(Option::is_some) {
        for slot in &mut requests {
            if let Some(request) = slot
                && request.as_mut().poll(&mut context).is_ready()
            {
                *slot = None;
            }
        }
    }
    let kept = events.events();
    let mut numbers: Vec<_> = kept.iter().map(|event| event.number).collect();
    assert!(!numbers.is_sorted());
    numbers.sort_unstable();
    assert_eq!(numbers, (0..20).collect::<Vec<_>>());
    Ok(())
}

#[test]
fn numbers_have_no_gaps_across_threads() -> TestResult {
    let events = MemoryEventStore::default();
    let closures = start(10, views(rules()?), events.clone());
    thread::scope(|scope| {
        for _ in 0..8 {
            scope.spawn(|| {
                for _ in 0..25 {
                    ask(&closures, &file(VIEWER), "alice");
                }
            });
        }
    });
    let mut numbers: Vec<_> = events.events().iter().map(|event| event.number).collect();
    numbers.sort_unstable();
    assert_eq!(numbers, (0..200).collect::<Vec<_>>());
    Ok(())
}

#[test]
fn a_request_can_move_between_threads() -> TestResult {
    fn moves<T: Send>(_: &T) {}
    let closures = start(10, views(rules()?), MemoryEventStore::default());
    let asked = question(&file(VIEWER), "alice");
    moves(&closures.probe(name("service"), asked));
    Ok(())
}

fn team() -> Subjectset {
    set(TEAM, "eng", MEMBER)
}

fn subjectsets() -> Vec<Subjectset> {
    vec![file(VIEWER), file(BANNED), team()]
}

fn facts() -> impl Strategy<Value = Vec<(Subjectset, Subject)>> {
    let subjects = vec![
        identity("alice"),
        Subject::Subjectset(file(VIEWER)),
        Subject::Subjectset(team()),
    ];
    let fact = (
        proptest::sample::select(subjectsets()),
        proptest::sample::select(subjects),
    );
    proptest::collection::vec(fact, 0..8)
}

proptest! {
    #[test]
    fn no_verdict_is_returned_without_its_event_stored(
        facts in facts(),
        failures in proptest::collection::vec(
            (proptest::sample::select(subjectsets()), any_error()),
            0..3,
        ),
        head in prop_oneof![8 => Just(Ok(Revision(10))), 1 => any_error().prop_map(Err)],
        floor in proptest::option::of(5u64..15),
        keeping in prop_oneof![Just(Keeping::Up), Just(Keeping::Down), Just(Keeping::Unacknowledged)],
    ) {
        let mut history = rules()?;
        for (subjectset, subject) in &facts {
            history = history.write(Revision(2), subjectset, subject);
        }
        let mut factory = views(history);
        factory.fact_errors = failures;
        let events = MemoryEventStore::default();
        let store = events.clone().keeping(keeping);
        let closures = start_at(head, factory.clone(), store, 100);
        let asked = Question {
            floor: floor.map(Revision),
            ..question(&file(VIEWER), "alice")
        };
        let reply = spin_on(closures.probe(name("service"), asked.clone()));
        let kept = events.events();
        if let CheckResult::Member(revision) | CheckResult::NotMember(revision) = reply {
            prop_assert!(matches!(keeping, Keeping::Up));
            prop_assert!(kept.iter().any(|event| event.result == reply
                && event.revision == Some(revision)
                && event.question == asked));
            let (relations, facts) = factory.readers(revision);
            let limit = DepthLimit::default();
            let evaluated = spin_on(sungma_check::evaluate(
                &relations, &facts, &asked.set, &asked.subject, limit,
            ));
            prop_assert_eq!(
                matches!(evaluated, Ok(Verdict::Member(_))),
                matches!(reply, CheckResult::Member(_))
            );
        }
        prop_assert_eq!(kept.len(), usize::from(!matches!(keeping, Keeping::Down)));
    }
}
