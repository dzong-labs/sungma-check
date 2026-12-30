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
    BANNED, EDITOR, FILE, MEMBER, OWNER, PARENT, TEAM, TestResult, VIEWER, any_error, computed,
    declare, down, excl, file, garbled, id, identity, identity_number, number, resource, set,
};
use proptest::prelude::*;
use sungma_check::{
    Answers, Asked, CheckResult, Closures, DepthLimit, Event, EventId, EventStore, Fact,
    HeadReader, Identity, IdentityId, Name, NameId, NameReader, NamedResource, NamedSubject,
    NamedSubjectset, ProcessId, Question, ReadError, ReaderFactory, Reason, Recording, Resource,
    ResourceId, ResourceName, Revision, Subject, Subjectset, Verdict,
    testkit::{Expr, History, Keeping, MemoryEventStore, MemoryNames, MemoryReader, spin_on},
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

type Log = Arc<Mutex<Vec<&'static str>>>;

fn note(log: &Log, call: &'static str) {
    log.lock()
        .unwrap_or_else(PoisonError::into_inner)
        .push(call);
}

struct Head {
    reply: Result<Revision, ReadError>,
    log: Log,
}

impl HeadReader for Head {
    async fn head(&self) -> Result<Revision, ReadError> {
        Yield(3).await;
        note(&self.log, "head");
        self.reply.clone()
    }
}

struct Names {
    table: MemoryNames,
    log: Log,
}

impl NameReader for Names {
    async fn ids(&self, asked: &Asked) -> Result<Answers, ReadError> {
        note(&self.log, "lookup");
        self.table.ids(asked).await
    }
}

#[derive(Clone, Default)]
struct Views {
    history: History,
    fact_errors: Vec<(Subjectset, ReadError)>,
    created: Arc<Mutex<Vec<Revision>>>,
    log: Log,
}

impl ReaderFactory for Views {
    type Relations = MemoryReader;
    type Facts = MemoryReader;

    fn readers(&self, revision: Revision) -> (MemoryReader, MemoryReader) {
        note(&self.log, "readers");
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
type Started<E> = Closures<Head, Names, Views, E, Ids>;

const RECORDED: [(&str, u32); 8] = [
    ("viewer", VIEWER.0),
    ("editor", EDITOR.0),
    ("owner", OWNER.0),
    ("banned", BANNED.0),
    ("member", MEMBER.0),
    ("parent", PARENT.0),
    ("file", FILE.0),
    ("team", TEAM.0),
];

const RESOURCES: [&str; 4] = ["x", "eng", "ops", "specs"];

const IDENTITIES: [&str; 3] = ["alice", "bob", "team:eng#member"];

fn table() -> MemoryNames {
    let names = RECORDED
        .iter()
        .fold(MemoryNames::default(), |table, (name, id)| {
            table.record(name, NameId(*id))
        });
    let resources = RESOURCES.iter().fold(names, |table, resource| {
        table.record_resource(resource, ResourceId(number(resource)))
    });
    IDENTITIES.iter().fold(resources, |table, identity| {
        table.record_identity(identity, IdentityId(identity_number(identity)))
    })
}

fn start_at<E: EventStore + Sync>(
    reply: Result<Revision, ReadError>,
    views: Views,
    events: E,
    limit: u32,
) -> Started<E> {
    start_with(table(), reply, views, events, limit)
}

fn start_with<E: EventStore + Sync>(
    table: MemoryNames,
    reply: Result<Revision, ReadError>,
    views: Views,
    events: E,
    limit: u32,
) -> Started<E> {
    let log = views.log.clone();
    let head = Head {
        reply,
        log: log.clone(),
    };
    let names = Names { table, log };
    let issued = AtomicU64::new(100);
    let ids: Ids = Box::new(move || EventId(u128::from(issued.fetch_add(1, Ordering::Relaxed))));
    Closures::new(PROCESS, head, names, views, events, ids, DepthLimit(limit))
}

fn start<E: EventStore + Sync>(head: u64, views: Views, events: E) -> Started<E> {
    start_at(Ok(Revision(head)), views, events, 100)
}

fn name(subject: &str) -> Identity {
    Identity::new(subject)
}

fn name_of(id: u32) -> &'static str {
    let recorded = RECORDED.iter().find(|(_, held)| *held == id);
    recorded.map_or("unrecorded", |(name, _)| *name)
}

fn resource_of(id: ResourceId) -> &'static str {
    let recorded = RESOURCES.iter().find(|resource| number(resource) == id.0);
    recorded.map_or("unrecorded", |resource| *resource)
}

fn named_resource(namespace: &str, id: &str) -> NamedResource {
    NamedResource {
        namespace: Name::new(namespace),
        id: ResourceName::new(id),
    }
}

fn named_set(namespace: &str, id: &str, relation: &str) -> NamedSubjectset {
    NamedSubjectset {
        resource: named_resource(namespace, id),
        relation: Name::new(relation),
    }
}

fn named(subjectset: &Subjectset) -> NamedSubjectset {
    let Resource { namespace, id } = &subjectset.resource;
    named_set(
        name_of(namespace.0),
        resource_of(*id),
        name_of(subjectset.relation.0),
    )
}

fn asking(set: NamedSubjectset, subject: NamedSubject) -> Question {
    Question {
        set,
        subject,
        floor: None,
    }
}

fn person(subject: &str) -> NamedSubject {
    NamedSubject::Identity(name(subject))
}

fn question(subjectset: &Subjectset, subject: &str) -> Question {
    asking(named(subjectset), person(subject))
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
    assert_eq!(created(&factory), [Revision(10)]);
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
        let names = table();
        let closures = start_with(names.clone(), head, factory.clone(), events.clone(), 100);
        let asked = Question {
            floor: Some(Revision(11)),
            ..question(&file(VIEWER), "alice")
        };
        assert_eq!(spin_on(closures.probe(name("service"), asked)), reply);
        assert_eq!(told(only(&events)), Some((reply, revision, vec![reason])));
        assert!(created(&factory).is_empty());
        assert!(names.calls().is_empty());
    }
}

#[test]
fn e50_two_checks_at_a_given_head_do_not_ask_the_store() -> TestResult {
    let events = MemoryEventStore::default();
    let history = write(rules()?, 3, &file(VIEWER), "alice");
    let factory = views(write(history, 8, &file(BANNED), "alice"));
    let closures = start(10, factory.clone(), events.clone());
    let asked = Question {
        floor: Some(Revision(5)),
        ..question(&file(VIEWER), "alice")
    };
    let reply = spin_on(closures.probe_at(Ok(Revision(5)), name("service"), asked.clone()));
    assert_eq!(reply, CheckResult::Member(Revision(5)));
    let event = only(&events);
    assert!(
        event
            .as_ref()
            .is_some_and(|event| event.caller == name("service") && event.question == asked)
    );
    assert_eq!(told(event), Some((reply, Some(Revision(5)), vec![])));
    let banned = question(&file(BANNED), "alice");
    let second = spin_on(closures.probe_at(Ok(Revision(5)), name("service"), banned));
    assert_eq!(second, CheckResult::NotMember(Revision(5)));
    let twice = ["lookup", "readers", "lookup", "readers"];
    assert_eq!(logged(&factory), twice);
    Ok(())
}

#[test]
fn e50_nothing_is_evaluated_at_a_given_head_that_cannot_be_used() {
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
        let closures = start(20, factory.clone(), events.clone());
        let asked = Question {
            floor: Some(Revision(11)),
            ..question(&file(VIEWER), "alice")
        };
        let given = spin_on(closures.probe_at(head, name("service"), asked));
        assert_eq!(given, reply);
        assert_eq!(told(only(&events)), Some((reply, revision, vec![reason])));
        assert!(logged(&factory).is_empty());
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
        for _ in 0..8 {
            assert!(request.as_mut().poll(&mut context).is_pending());
        }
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
    let subjects: Vec<String> = (0..20).map(|n| format!("subject{n}")).collect();
    let recorded = (0..).zip(&subjects).fold(table(), |table, (id, subject)| {
        table.record_identity(subject, IdentityId(id))
    });
    let closures = start_with(recorded, Ok(Revision(10)), views(rules()?), slow, 100);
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

fn call(names: &[&str], resources: &[&str], identities: &[&str]) -> Asked {
    Asked {
        names: names.iter().copied().map(Name::new).collect(),
        resources: resources.iter().copied().map(ResourceName::new).collect(),
        identities: identities.iter().copied().map(Identity::new).collect(),
    }
}

fn sorted_calls(names: &MemoryNames) -> Vec<Asked> {
    let mut calls = names.calls();
    for asked in &mut calls {
        asked.names.sort();
        asked.resources.sort();
        asked.identities.sort();
    }
    calls
}

fn logged(factory: &Views) -> Vec<&'static str> {
    let log = factory.log.lock();
    log.unwrap_or_else(PoisonError::into_inner).clone()
}

fn created(factory: &Views) -> Vec<Revision> {
    factory
        .created
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .clone()
}

#[test]
fn names_reach_the_evaluator_as_their_ids() -> TestResult {
    let same_text = NameId(TEAM.0);
    let history = declare(rules()?, 1, id(FILE, PARENT), &Expr::This)?;
    let history = declare(history, 1, id(TEAM, same_text), &Expr::This)?;
    let folder = resource(TEAM, "specs");
    let cases = [
        (
            set(TEAM, "eng", same_text),
            identity("alice"),
            named_set("team", "eng", "team"),
            person("alice"),
        ),
        (
            file(VIEWER),
            Subject::Subjectset(team()),
            named_set("file", "x", "viewer"),
            NamedSubject::Subjectset(named_set("team", "eng", "member")),
        ),
        (
            file(PARENT),
            Subject::ResourceMember(folder),
            named_set("file", "x", "parent"),
            NamedSubject::ResourceMember(named_resource("team", "specs")),
        ),
    ];
    for (set, subject, asked_set, asked_subject) in cases {
        let events = MemoryEventStore::default();
        let history = history.clone().write(Revision(3), &set, &subject);
        let closures = start(10, views(history), events.clone());
        let asked = asking(asked_set, asked_subject);
        let reply = spin_on(closures.probe(name("service"), asked));
        assert_eq!(reply, CheckResult::Member(Revision(10)));
        let grounds = only(&events).map(|event| event.grounds);
        assert_eq!(grounds, Some(vec![Fact { set, subject }]));
    }
    Ok(())
}

#[test]
fn one_lookup_holds_each_name_resource_id_and_identity_once() -> TestResult {
    let cases = [
        (
            asking(
                named_set("team", "eng", "member"),
                NamedSubject::Subjectset(named_set("team", "ops", "member")),
            ),
            vec!["member", "team"],
            vec!["eng", "ops"],
            vec![],
        ),
        (
            asking(
                named_set("file", "x", "viewer"),
                NamedSubject::Subjectset(named_set("team", "eng", "member")),
            ),
            vec!["file", "member", "team", "viewer"],
            vec!["eng", "x"],
            vec![],
        ),
        (
            asking(
                named_set("team", "eng", "team"),
                NamedSubject::ResourceMember(named_resource("team", "specs")),
            ),
            vec!["team"],
            vec!["eng", "specs"],
            vec![],
        ),
        (
            asking(named_set("team", "eng", "member"), person("eng")),
            vec!["member", "team"],
            vec!["eng"],
            vec!["eng"],
        ),
        (
            asking(
                named_set("team", "eng", "member"),
                NamedSubject::ResourceMember(named_resource("team", "eng")),
            ),
            vec!["member", "team"],
            vec!["eng"],
            vec![],
        ),
    ];
    for (asked, held, resources, identities) in cases {
        let names = table();
        let closures = start_with(
            names.clone(),
            Ok(Revision(10)),
            views(rules()?),
            MemoryEventStore::default(),
            100,
        );
        spin_on(closures.probe(name("service"), asked));
        assert_eq!(sorted_calls(&names), [call(&held, &resources, &identities)]);
    }
    Ok(())
}

#[test]
fn names_are_looked_up_after_the_head_is_read() -> TestResult {
    let factory = views(rules()?);
    let closures = start(10, factory.clone(), MemoryEventStore::default());
    ask(&closures, &file(VIEWER), "alice");
    assert_eq!(logged(&factory), ["head", "lookup", "readers"]);
    Ok(())
}

#[test]
fn a_lookup_that_fails_is_an_error() -> TestResult {
    let cases = [
        (table().fail(down()), RETRY, Reason::FailedRead),
        (table().fail(garbled()), NO_RETRY, Reason::BadData),
        (table().leave_out("file"), NO_RETRY, Reason::BadData),
        (table().leave_out("viewer"), NO_RETRY, Reason::BadData),
        (table().leave_out_resource("x"), NO_RETRY, Reason::BadData),
        (
            table().leave_out_identity("alice"),
            NO_RETRY,
            Reason::BadData,
        ),
    ];
    for (names, reply, reason) in cases {
        let events = MemoryEventStore::default();
        let factory = views(write(rules()?, 3, &file(VIEWER), "alice"));
        let closures = start_with(
            names,
            Ok(Revision(10)),
            factory.clone(),
            events.clone(),
            100,
        );
        let asked = question(&file(VIEWER), "alice");
        assert_eq!(
            spin_on(closures.probe(name("service"), asked.clone())),
            reply
        );
        let event = only(&events);
        assert!(event.as_ref().is_some_and(|event| event.question == asked));
        assert!(event.as_ref().is_some_and(|event| event.grounds.is_empty()));
        assert_eq!(told(event), Some((reply, Some(Revision(10)), vec![reason])));
        assert!(created(&factory).is_empty());
    }
    Ok(())
}

#[test]
fn a_name_with_no_record_is_not_defined() -> TestResult {
    let viewer = || named_set("file", "x", "viewer");
    let cases = [
        asking(named_set("folder", "x", "viewer"), person("alice")),
        asking(named_set("file", "x", "reader"), person("alice")),
        asking(
            viewer(),
            NamedSubject::Subjectset(named_set("group", "eng", "member")),
        ),
        asking(
            viewer(),
            NamedSubject::Subjectset(named_set("team", "eng", "admin")),
        ),
        asking(
            viewer(),
            NamedSubject::ResourceMember(named_resource("folder", "specs")),
        ),
    ];
    for asked in cases {
        answered_by_the_lookup(asked, vec![Reason::NotDefined])?;
    }
    Ok(())
}

#[test]
fn a_recorded_name_with_no_live_relation_has_no_reason() -> TestResult {
    let events = MemoryEventStore::default();
    let factory = views(rules()?);
    let closures = start_with(
        table().record("reader", NameId(20)),
        Ok(Revision(10)),
        factory.clone(),
        events.clone(),
        100,
    );
    let asked = asking(named_set("file", "x", "reader"), person("alice"));
    let reply = spin_on(closures.probe(name("service"), asked));
    assert_eq!(reply, CheckResult::NotMember(Revision(10)));
    assert_eq!(
        told(only(&events)),
        Some((reply, Some(Revision(10)), vec![]))
    );
    assert_eq!(created(&factory), [Revision(10)]);
    Ok(())
}

#[test]
fn an_identity_is_looked_up_as_one_text() -> TestResult {
    let names = table();
    let history = rules()?.write(Revision(3), &file(VIEWER), &Subject::Subjectset(team()));
    let closures = start_with(
        names.clone(),
        Ok(Revision(10)),
        views(history),
        MemoryEventStore::default(),
        100,
    );
    let reply = ask(&closures, &file(VIEWER), "team:eng#member");
    assert_eq!(reply, CheckResult::NotMember(Revision(10)));
    let expected = call(&["file", "viewer"], &["x"], &["team:eng#member"]);
    assert_eq!(sorted_calls(&names), [expected]);
    Ok(())
}

#[test]
fn one_text_is_looked_up_as_a_resource_id_and_as_an_identity() -> TestResult {
    let members = set(TEAM, "eng", MEMBER);
    let alices = set(TEAM, "alice", MEMBER);
    let history = rules()?.write(Revision(3), &members, &identity("eng"));
    let history = history.write(Revision(3), &alices, &identity("alice"));
    let both = table().record_identity("eng", IdentityId(identity_number("eng")));
    let cases = [
        (
            both,
            named_set("team", "eng", "member"),
            "eng",
            Some(Fact {
                set: members,
                subject: identity("eng"),
            }),
        ),
        (table(), named_set("team", "eng", "member"), "eng", None),
        (table(), named_set("team", "alice", "member"), "alice", None),
    ];
    for (names, asked_set, text, ground) in cases {
        let events = MemoryEventStore::default();
        let factory = views(history.clone());
        let closures = start_with(
            names.clone(),
            Ok(Revision(10)),
            factory.clone(),
            events.clone(),
            100,
        );
        let reply = spin_on(closures.probe(name("service"), asking(asked_set, person(text))));
        let expected = match ground {
            Some(_) => CheckResult::Member(Revision(10)),
            None => CheckResult::NotMember(Revision(10)),
        };
        assert_eq!(reply, expected);
        assert_eq!(created(&factory).is_empty(), ground.is_none());
        let grounds = only(&events).map(|event| event.grounds);
        assert_eq!(grounds, Some(ground.into_iter().collect()));
        let asked = call(&["member", "team"], &[text], &[text]);
        assert_eq!(sorted_calls(&names), [asked]);
        assert_eq!(
            told(only(&events)),
            Some((reply, Some(Revision(10)), vec![]))
        );
    }
    Ok(())
}

fn answered_by_the_lookup(asked: Question, reasons: Vec<Reason>) -> TestResult {
    let events = MemoryEventStore::default();
    let factory = views(write(rules()?, 3, &file(VIEWER), "alice"));
    let names = table();
    let closures = start_with(
        names.clone(),
        Ok(Revision(10)),
        factory.clone(),
        events.clone(),
        100,
    );
    let reply = spin_on(closures.probe(name("service"), asked.clone()));
    assert_eq!(reply, CheckResult::NotMember(Revision(10)));
    let event = only(&events);
    assert!(event.as_ref().is_some_and(|event| event.question == asked));
    assert!(event.as_ref().is_some_and(|event| event.grounds.is_empty()));
    assert_eq!(told(event), Some((reply, Some(Revision(10)), reasons)));
    assert!(created(&factory).is_empty());
    assert_eq!(names.calls().len(), 1);
    Ok(())
}

#[test]
fn e51_a_resource_id_or_identity_with_no_record_is_not_member() -> TestResult {
    let viewer = || named_set("file", "x", "viewer");
    let cases = [
        asking(named_set("file", "unseen", "viewer"), person("alice")),
        asking(viewer(), person("stranger")),
        asking(
            viewer(),
            NamedSubject::Subjectset(named_set("team", "unseen", "member")),
        ),
        asking(
            viewer(),
            NamedSubject::ResourceMember(named_resource("team", "unseen")),
        ),
    ];
    for asked in cases {
        answered_by_the_lookup(asked, vec![])?;
    }
    Ok(())
}

#[test]
fn a_name_with_no_record_wins_over_a_resource_id_or_identity_with_none() -> TestResult {
    let cases = [
        asking(named_set("folder", "unseen", "viewer"), person("alice")),
        asking(named_set("file", "x", "reader"), person("stranger")),
        asking(
            named_set("file", "x", "viewer"),
            NamedSubject::Subjectset(named_set("team", "unseen", "admin")),
        ),
    ];
    for asked in cases {
        answered_by_the_lookup(asked, vec![Reason::NotDefined])?;
    }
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
                &relations, &facts, &file(VIEWER), &identity("alice"), limit,
            ));
            prop_assert_eq!(
                matches!(evaluated, Ok(Verdict::Member(_))),
                matches!(reply, CheckResult::Member(_))
            );
        }
        prop_assert_eq!(kept.len(), usize::from(!matches!(keeping, Keeping::Down)));
    }
}
