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
    DepthLimit, Endpoint, Event, EventId, EventStore, Fact, HeadReader, Identity, NameId,
    NamespaceId, ProcessId, Question, ReadError, ReaderFactory, Reason, Recording, Relation,
    RelationId, RelationReader, Reply, Revision, Subject, Subjectset, Verdict,
    testkit::{Expr, History, Keeping, MemoryEventStore, MemoryReader, spin_on},
};

const SUNGMA: NamespaceId = NamespaceId(9);
const INVOICE: NamespaceId = NamespaceId(3);
const READER: NameId = NameId(20);
const AUDITOR: NameId = NameId(21);
const PAYER: NameId = NameId(22);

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
    relation_errors: Vec<(RelationId, ReadError)>,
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
        for (relation, error) in &self.relation_errors {
            view = view.fail_relation(*relation, error.clone());
        }
        for (subjectset, error) in &self.fact_errors {
            view = view.fail_facts(subjectset, error.clone());
        }
        (view.clone(), view)
    }
}

fn readers_of(relation: RelationId, epoch: Revision) -> Subjectset {
    let name = format!("{}/{}@{}", relation.namespace.0, relation.name.0, epoch.0);
    set(SUNGMA, &name, READER)
}

type Ids = Box<dyn Fn() -> EventId + Send + Sync>;
type Served<E> = Endpoint<Head, Views, fn(RelationId, Revision) -> Subjectset, E, Ids>;

fn endpoint_at<E: EventStore + Sync>(
    reply: Result<Revision, ReadError>,
    views: Views,
    events: E,
    limit: u32,
) -> Served<E> {
    let issued = AtomicU64::new(100);
    let ids: Ids = Box::new(move || EventId(u128::from(issued.fetch_add(1, Ordering::Relaxed))));
    Endpoint::new(
        PROCESS,
        Head(reply),
        views,
        readers_of,
        events,
        ids,
        DepthLimit(limit),
    )
}

fn endpoint<E: EventStore + Sync>(head: u64, views: Views, events: E) -> Served<E> {
    endpoint_at(Ok(Revision(head)), views, events, 100)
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

fn readers(relation: RelationId) -> Subjectset {
    readers_of(relation, Revision(1))
}

fn rules(reader: &Expr) -> Result<History, ReadError> {
    let mut history = declare(History::default(), 1, id(SUNGMA, READER), reader)?;
    history = declare(history, 1, id(SUNGMA, AUDITOR), &Expr::This)?;
    let without_banned = excl(Expr::This, computed(BANNED));
    history = declare(history, 1, id(FILE, VIEWER), &without_banned)?;
    for relation in [BANNED, EDITOR, OWNER] {
        history = declare(history, 1, id(FILE, relation), &Expr::This)?;
    }
    for relation in [VIEWER, PAYER] {
        history = declare(history, 1, id(INVOICE, relation), &Expr::This)?;
    }
    declare(history, 1, id(TEAM, MEMBER), &Expr::This)
}

fn service_may_ask() -> Result<History, ReadError> {
    Ok(write(
        rules(&Expr::This)?,
        2,
        &readers(id(FILE, VIEWER)),
        "service",
    ))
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

fn ask<E: EventStore + Sync>(served: &Served<E>, subjectset: &Subjectset, subject: &str) -> Reply {
    spin_on(served.serve(name("service"), question(subjectset, subject)))
}

fn only(events: &MemoryEventStore) -> Option<Event> {
    match events.events().as_slice() {
        [event] => Some(event.clone()),
        _ => None,
    }
}

fn told(event: Option<Event>) -> Option<(Reply, Option<Revision>, Vec<Reason>)> {
    event.map(|event| (event.answer, event.revision, event.reasons))
}

const RETRY: Reply = Reply::Error { retry: true };
const NO_RETRY: Reply = Reply::Error { retry: false };

#[test]
fn a_member_is_recorded_with_its_grounds() -> TestResult {
    let events = MemoryEventStore::default();
    let history = write(service_may_ask()?, 3, &file(VIEWER), "alice");
    let served = endpoint(10, views(history), events.clone());
    let asked = Question {
        floor: Some(Revision(10)),
        ..question(&file(VIEWER), "alice")
    };
    let reply = spin_on(served.serve(name("service"), asked.clone()));
    assert_eq!(reply, Reply::Member(Revision(10)));
    let expected = Event {
        id: EventId(100),
        process: PROCESS,
        number: 0,
        caller: name("service"),
        question: asked,
        answer: reply,
        revision: Some(Revision(10)),
        grounds: vec![Fact {
            set: file(VIEWER),
            subject: identity("alice"),
        }],
        reasons: Vec::new(),
    };
    assert_eq!(events.events(), [expected]);
    Ok(())
}

#[test]
fn not_member_has_no_grounds_and_no_reasons() -> TestResult {
    let events = MemoryEventStore::default();
    let served = endpoint(10, views(service_may_ask()?), events.clone());
    let reply = ask(&served, &file(VIEWER), "bob");
    assert_eq!(reply, Reply::NotMember(Revision(10)));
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
        let served = endpoint_at(head, factory.clone(), events.clone(), 100);
        let asked = Question {
            floor: Some(Revision(11)),
            ..question(&file(VIEWER), "alice")
        };
        assert_eq!(spin_on(served.serve(name("service"), asked)), reply);
        assert_eq!(told(only(&events)), Some((reply, revision, vec![reason])));
        assert!(factory.created.lock().is_ok_and(|made| made.is_empty()));
    }
}

#[test]
fn e9_no_live_relation() -> TestResult {
    let retired = service_may_ask()?.retire_relation(Revision(5), id(FILE, VIEWER));
    for subjectset in [file(VIEWER), file(NameId(99))] {
        let events = MemoryEventStore::default();
        let served = endpoint(10, views(retired.clone()), events.clone());
        assert_eq!(ask(&served, &subjectset, "alice"), Reply::Refused);
        assert_eq!(
            told(only(&events)),
            Some((Reply::Refused, Some(Revision(10)), vec![Reason::NotReader]))
        );
    }
    Ok(())
}

#[test]
fn the_readers_of_a_retired_relation_do_not_pass_to_a_later_one() -> TestResult {
    let history = service_may_ask()?.retire_relation(Revision(5), id(FILE, VIEWER));
    let history = declare(history, 6, id(FILE, VIEWER), &Expr::This)?;
    let served = endpoint(10, views(history.clone()), MemoryEventStore::default());
    assert_eq!(ask(&served, &file(VIEWER), "alice"), Reply::Refused);
    let added = write(
        history,
        7,
        &readers_of(id(FILE, VIEWER), Revision(6)),
        "service",
    );
    let served = endpoint(10, views(added), MemoryEventStore::default());
    assert_eq!(
        ask(&served, &file(VIEWER), "alice"),
        Reply::NotMember(Revision(10))
    );
    Ok(())
}

struct Counted {
    view: MemoryReader,
    reads: Arc<Mutex<Vec<RelationId>>>,
}

impl RelationReader for Counted {
    async fn relation(&self, id: RelationId) -> Result<Option<Relation>, ReadError> {
        self.reads
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(id);
        self.view.relation(id).await
    }
}

struct Counting {
    views: Views,
    reads: Arc<Mutex<Vec<RelationId>>>,
}

impl ReaderFactory for Counting {
    type Relations = Counted;
    type Facts = MemoryReader;

    fn readers(&self, revision: Revision) -> (Counted, MemoryReader) {
        let (view, facts) = self.views.readers(revision);
        let reads = Arc::clone(&self.reads);
        (Counted { view, reads }, facts)
    }
}

#[test]
fn an_admitted_check_reads_the_relation_asked_about_once() -> TestResult {
    let history = write(service_may_ask()?, 3, &file(VIEWER), "alice");
    let reads = Arc::default();
    let factory = Counting {
        views: views(history),
        reads: Arc::clone(&reads),
    };
    let served = Endpoint::new(
        PROCESS,
        Head(Ok(Revision(10))),
        factory,
        readers_of,
        MemoryEventStore::default(),
        || EventId(0),
        DepthLimit::default(),
    );
    let asked = question(&file(VIEWER), "alice");
    let reply = spin_on(served.serve(name("service"), asked));
    assert_eq!(reply, Reply::Member(Revision(10)));
    let asked_about = reads.lock().map(|reads| {
        reads
            .iter()
            .filter(|read| **read == id(FILE, VIEWER))
            .count()
    });
    assert!(asked_about.is_ok_and(|count| count == 1));
    Ok(())
}

#[test]
fn e27_the_event_store_is_down() -> TestResult {
    let events = MemoryEventStore::default().keeping(Keeping::Down);
    let history = write(service_may_ask()?, 3, &file(VIEWER), "alice");
    let served = endpoint(10, views(history), events.clone());
    for subject in ["alice", "bob"] {
        assert_eq!(ask(&served, &file(VIEWER), subject), RETRY);
    }
    assert_eq!(ask(&served, &file(OWNER), "alice"), Reply::Refused);
    assert!(events.events().is_empty());
    Ok(())
}

#[test]
fn e27_an_error_that_cannot_be_recorded_says_to_retry() -> TestResult {
    let history = contradictory(service_may_ask()?);
    let served = endpoint(
        10,
        views(history),
        MemoryEventStore::default().keeping(Keeping::Down),
    );
    assert_eq!(ask(&served, &file(VIEWER), "alice"), RETRY);
    let unread = endpoint_at(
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
    let history = write(service_may_ask()?, 3, &file(VIEWER), "alice");
    let events = MemoryEventStore::default().keeping(Keeping::Unacknowledged);
    let served = endpoint(10, views(history.clone()), events.clone());
    for _ in 0..2 {
        assert_eq!(ask(&served, &file(VIEWER), "alice"), RETRY);
    }
    let kept: Vec<_> = events
        .events()
        .into_iter()
        .map(|event| (event.id, event.number, event.answer))
        .collect();
    let member = Reply::Member(Revision(10));
    assert_eq!(kept, [(EventId(100), 0, member), (EventId(101), 1, member)]);

    let stopped = MemoryEventStore::default();
    let served = endpoint(10, views(history), Stalls(stopped.clone()));
    {
        let request = served.serve(name("service"), question(&file(VIEWER), "alice"));
        let mut request = pin!(request);
        let mut context = Context::from_waker(Waker::noop());
        assert!(request.as_mut().poll(&mut context).is_pending());
    }
    assert_eq!(only(&stopped).map(|event| event.answer), Some(member));
    Ok(())
}

#[test]
fn e31_no_longer_a_reader() -> TestResult {
    let reader = readers(id(FILE, VIEWER));
    let history = write(rules(&Expr::This)?, 2, &reader, "service").retire(
        Revision(101),
        &reader,
        &identity("service"),
    );
    let history = write(history, 102, &file(VIEWER), "bob");
    for (head, reply) in [
        (100, Reply::NotMember(Revision(100))),
        (102, Reply::Refused),
    ] {
        let factory = views(history.clone());
        let served = endpoint(head, factory.clone(), MemoryEventStore::default());
        assert_eq!(ask(&served, &file(VIEWER), "bob"), reply);
        let made = factory.created.lock().map(|made| made.clone());
        assert!(made.is_ok_and(|made| made == [Revision(head)]));
    }
    Ok(())
}

#[test]
fn e42_a_reader_of_one_relation() -> TestResult {
    let history = write(
        rules(&Expr::This)?,
        2,
        &readers(id(INVOICE, VIEWER)),
        "billing",
    );
    let served = endpoint(10, views(history), MemoryEventStore::default());
    let billing = |subjectset: Subjectset| {
        spin_on(served.serve(name("billing"), question(&subjectset, "alice")))
    };
    assert_eq!(
        billing(set(INVOICE, "7", VIEWER)),
        Reply::NotMember(Revision(10))
    );
    assert_eq!(billing(set(INVOICE, "7", PAYER)), Reply::Refused);
    assert_eq!(billing(file(VIEWER)), Reply::Refused);
    Ok(())
}

#[test]
fn e47_a_refused_request() -> TestResult {
    let events = MemoryEventStore::default();
    let served = endpoint(10, views(rules(&Expr::This)?), events.clone());
    let sets = [
        set(INVOICE, "7", VIEWER),
        set(INVOICE, "7", PAYER),
        file(VIEWER),
    ];
    for subjectset in &sets {
        let asked = question(subjectset, "alice");
        let reply = spin_on(served.serve(name("billing"), asked));
        assert_eq!(reply, Reply::Refused);
    }
    let kept: Vec<_> = events
        .events()
        .into_iter()
        .map(|event| {
            (
                event.caller,
                event.question.set,
                event.answer,
                event.reasons,
            )
        })
        .collect();
    let expected: Vec<_> = sets
        .into_iter()
        .map(|subjectset| {
            let why = vec![Reason::NotReader];
            (name("billing"), subjectset, Reply::Refused, why)
        })
        .collect();
    assert_eq!(kept, expected);
    Ok(())
}

fn through_a_fact_or_an_auditor() -> Result<History, ReadError> {
    let either = Expr::Union(vec![computed(AUDITOR), Expr::This]);
    let reader = readers(id(FILE, VIEWER));
    Ok(write(rules(&either)?, 2, &reader, "service"))
}

fn auditors() -> Subjectset {
    Subjectset {
        resource: readers(id(FILE, VIEWER)).resource,
        relation: AUDITOR,
    }
}

#[test]
fn an_error_holds_a_failed_read_of_who_may_ask() -> TestResult {
    let events = MemoryEventStore::default();
    let mut factory = views(contradictory(through_a_fact_or_an_auditor()?));
    factory.fact_errors.push((auditors(), down()));
    let served = endpoint(10, factory, events.clone());
    assert_eq!(ask(&served, &file(VIEWER), "alice"), RETRY);
    assert_eq!(
        told(only(&events)),
        Some((RETRY, Some(Revision(10)), vec![Reason::FailedRead]))
    );
    Ok(())
}

#[test]
fn an_error_holds_what_both_evaluations_met() -> TestResult {
    let events = MemoryEventStore::default();
    let history = write(through_a_fact_or_an_auditor()?, 3, &file(VIEWER), "alice");
    let mut factory = views(history);
    factory.fact_errors.push((auditors(), garbled()));
    factory.fact_errors.push((file(BANNED), down()));
    let served = endpoint(10, factory, events.clone());
    assert_eq!(ask(&served, &file(VIEWER), "alice"), RETRY);
    let why = vec![Reason::FailedRead, Reason::BadData];
    assert_eq!(told(only(&events)), Some((RETRY, Some(Revision(10)), why)));
    Ok(())
}

#[test]
fn a_verdict_despite_trouble_in_who_may_ask() -> TestResult {
    let events = MemoryEventStore::default();
    let history = write(through_a_fact_or_an_auditor()?, 3, &file(VIEWER), "alice");
    let mut factory = views(history);
    factory.fact_errors.push((auditors(), down()));
    let served = endpoint(10, factory, events.clone());
    let reply = ask(&served, &file(VIEWER), "alice");
    assert_eq!(reply, Reply::Member(Revision(10)));
    assert_eq!(
        told(only(&events)),
        Some((reply, Some(Revision(10)), vec![]))
    );
    Ok(())
}

#[test]
fn a_contradictory_subject_says_not_to_retry() -> TestResult {
    let events = MemoryEventStore::default();
    let served = endpoint(10, views(contradictory(service_may_ask()?)), events.clone());
    assert_eq!(ask(&served, &file(VIEWER), "alice"), NO_RETRY);
    assert_eq!(
        told(only(&events)),
        Some((NO_RETRY, Some(Revision(10)), vec![Reason::Contradictory]))
    );
    Ok(())
}

#[test]
fn a_passed_limit_is_a_reason() -> TestResult {
    let events = MemoryEventStore::default();
    let team = set(TEAM, "eng", MEMBER);
    let history = service_may_ask()?.write(Revision(3), &file(VIEWER), &Subject::Subjectset(team));
    let served = endpoint_at(Ok(Revision(10)), views(history), events.clone(), 0);
    assert_eq!(ask(&served, &file(VIEWER), "alice"), NO_RETRY);
    assert_eq!(
        told(only(&events)),
        Some((NO_RETRY, Some(Revision(10)), vec![Reason::Limit]))
    );
    Ok(())
}

#[test]
fn the_refusal_is_the_same_for_every_cause() -> TestResult {
    let reader = readers(id(FILE, VIEWER));
    let asked = id(FILE, VIEWER);
    let nobody = views(rules(&Expr::This)?);
    let failing_relation = |error: ReadError| -> Result<Views, ReadError> {
        let mut factory = views(service_may_ask()?);
        factory.relation_errors.push((asked, error));
        Ok(factory)
    };
    let failing_readers = |error: ReadError| -> Result<Views, ReadError> {
        let mut factory = views(service_may_ask()?);
        factory.fact_errors.push((reader.clone(), error));
        Ok(factory)
    };
    let looped = write(
        rules(&excl(Expr::This, computed(READER)))?,
        2,
        &reader,
        "service",
    );
    let nested = rules(&Expr::This)?.write(
        Revision(2),
        &reader,
        &Subject::Subjectset(set(TEAM, "eng", MEMBER)),
    );
    let cases = [
        (nobody, 100, Reason::NotReader),
        (failing_relation(down())?, 100, Reason::FailedRead),
        (failing_relation(garbled())?, 100, Reason::BadData),
        (failing_readers(down())?, 100, Reason::FailedRead),
        (failing_readers(garbled())?, 100, Reason::BadData),
        (views(looped), 100, Reason::Contradictory),
        (views(nested), 0, Reason::Limit),
    ];
    for (factory, limit, reason) in cases {
        let events = MemoryEventStore::default();
        let served = endpoint_at(Ok(Revision(10)), factory, events.clone(), limit);
        assert_eq!(ask(&served, &file(VIEWER), "alice"), Reply::Refused);
        assert_eq!(
            told(only(&events)),
            Some((Reply::Refused, Some(Revision(10)), vec![reason]))
        );
    }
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
    let served = endpoint(10, views(service_may_ask()?), slow);
    let subjects: Vec<String> = (0..20).map(|n| format!("subject{n}")).collect();
    let mut requests: Vec<_> = subjects
        .iter()
        .map(|subject| {
            let asked = question(&file(VIEWER), subject);
            Some(Box::pin(served.serve(name("service"), asked)))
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
    let served = endpoint(10, views(service_may_ask()?), events.clone());
    thread::scope(|scope| {
        for _ in 0..8 {
            scope.spawn(|| {
                for _ in 0..25 {
                    ask(&served, &file(VIEWER), "alice");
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
    let served = endpoint(10, views(service_may_ask()?), MemoryEventStore::default());
    let asked = question(&file(VIEWER), "alice");
    moves(&served.serve(name("service"), asked));
    Ok(())
}

fn subjectsets() -> Vec<Subjectset> {
    vec![
        file(VIEWER),
        file(BANNED),
        readers(id(FILE, VIEWER)),
        auditors(),
    ]
}

fn facts() -> impl Strategy<Value = Vec<(Subjectset, Subject)>> {
    let subjects = vec![
        identity("alice"),
        identity("service"),
        Subject::Subjectset(file(VIEWER)),
        Subject::Subjectset(auditors()),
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
        let mut history = rules(&Expr::Union(vec![Expr::This, computed(AUDITOR)]))?;
        for (subjectset, subject) in &facts {
            history = history.write(Revision(2), subjectset, subject);
        }
        let mut factory = views(history);
        factory.fact_errors = failures;
        let events = MemoryEventStore::default();
        let store = events.clone().keeping(keeping);
        let served = endpoint_at(head, factory.clone(), store, 100);
        let asked = Question {
            floor: floor.map(Revision),
            ..question(&file(VIEWER), "alice")
        };
        let reply = spin_on(served.serve(name("service"), asked.clone()));
        let kept = events.events();
        if let Reply::Member(revision) | Reply::NotMember(revision) = reply {
            prop_assert!(matches!(keeping, Keeping::Up));
            prop_assert!(kept.iter().any(|event| event.answer == reply
                && event.revision == Some(revision)
                && event.question == asked));
            let (relations, facts) = factory.readers(revision);
            let limit = DepthLimit::default();
            let evaluated = spin_on(sungma_check::evaluate(
                &relations, &facts, &asked.set, &asked.subject, limit,
            ));
            prop_assert_eq!(
                matches!(evaluated, Ok(Verdict::Member(_))),
                matches!(reply, Reply::Member(_))
            );
        }
        prop_assert_eq!(kept.len(), usize::from(!matches!(keeping, Keeping::Down)));
    }
}
