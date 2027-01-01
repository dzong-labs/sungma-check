mod common;

use std::{
    future::Future,
    pin::Pin,
    sync::{Arc, Mutex, PoisonError},
    task::{Context, Poll},
};

use common::{
    BANNED, EDITOR, FILE, MEMBER, OWNER, PARENT, TEAM, TestResult, VIEWER, any_error, computed,
    declare, down, excl, file, garbled, hash, id, identity, number, resource, set,
};
use proptest::prelude::*;
use sungma_check::{
    Answers, Asked, CheckError, Closures, Decision, DepthLimit, Fact, HeadReader, Identity,
    IdentityId, Name, NameId, NameReader, NamedResource, NamedSubject, NamedSubjectset, Question,
    ReadError, ReaderFactory, Reason, RelationId, Resource, ResourceId, ResourceName, Revision,
    Subject, Subjectset, Verdict,
    testkit::{Expr, History, MemoryNames, MemoryReader, spin_on},
};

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
    relation_errors: Vec<(RelationId, ReadError)>,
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
        for (relation, error) in &self.relation_errors {
            view = view.fail_relation(*relation, error.clone());
        }
        (view.clone(), view)
    }
}

type Started = Closures<Head, Names, Views>;
type Checked = Result<Decision, CheckError>;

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
        table.record_identity(identity, IdentityId(hash(identity)))
    })
}

fn start_at(reply: Result<Revision, ReadError>, views: Views, limit: u32) -> Started {
    start_with(table(), reply, views, limit)
}

fn start_with(
    table: MemoryNames,
    reply: Result<Revision, ReadError>,
    views: Views,
    limit: u32,
) -> Started {
    let log = views.log.clone();
    let head = Head {
        reply,
        log: log.clone(),
    };
    Closures::new(head, Names { table, log }, views, DepthLimit(limit))
}

fn start(head: u64, views: Views) -> Started {
    start_at(Ok(Revision(head)), views, 100)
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

fn ask(closures: &Started, subjectset: &Subjectset, subject: &str) -> Checked {
    spin_on(closures.probe(&question(subjectset, subject)))
}

fn member(revision: u64, grounds: Vec<Fact>) -> Checked {
    Ok(Decision {
        revision: Revision(revision),
        verdict: Verdict::Member(grounds),
        reason: None,
    })
}

fn not_member(revision: u64, reason: Option<Reason>) -> Checked {
    Ok(Decision {
        revision: Revision(revision),
        verdict: Verdict::NotMember,
        reason,
    })
}

fn error(revision: Option<u64>, reason: Reason) -> Checked {
    Err(CheckError {
        revision: revision.map(Revision),
        reasons: vec![reason],
    })
}

fn alice_views() -> Vec<Fact> {
    vec![Fact {
        set: file(VIEWER),
        subject: identity("alice"),
    }]
}

#[test]
fn a_member_comes_with_its_grounds() -> TestResult {
    let factory = views(write(rules()?, 3, &file(VIEWER), "alice"));
    let closures = start(10, factory.clone());
    let asked = Question {
        floor: Some(Revision(10)),
        ..question(&file(VIEWER), "alice")
    };
    assert_eq!(spin_on(closures.probe(&asked)), member(10, alice_views()));
    assert_eq!(created(&factory), [Revision(10)]);
    Ok(())
}

#[test]
fn not_member_has_no_reason() -> TestResult {
    let closures = start(10, views(rules()?));
    assert_eq!(ask(&closures, &file(VIEWER), "bob"), not_member(10, None));
    Ok(())
}

fn unusable_heads() -> [(Result<Revision, ReadError>, Checked); 3] {
    [
        (Ok(Revision(10)), error(Some(10), Reason::TokenAhead)),
        (Err(down()), error(None, Reason::FailedRead)),
        (Err(garbled()), error(None, Reason::BadData)),
    ]
}

#[test]
fn with_no_revision_nothing_is_evaluated_and_the_error_says_why() {
    for (head, expected) in unusable_heads() {
        let factory = Views::default();
        let names = table();
        let closures = start_with(names.clone(), head, factory.clone(), 100);
        let asked = Question {
            floor: Some(Revision(11)),
            ..question(&file(VIEWER), "alice")
        };
        assert_eq!(spin_on(closures.probe(&asked)), expected);
        assert!(created(&factory).is_empty());
        assert!(names.calls().is_empty());
    }
}

#[test]
fn e50_two_checks_at_a_given_revision_do_not_ask_for_the_head() -> TestResult {
    let history = write(rules()?, 3, &file(VIEWER), "alice");
    let factory = views(write(history, 8, &file(BANNED), "alice"));
    let closures = start(10, factory.clone());
    let asked = Question {
        floor: Some(Revision(11)),
        ..question(&file(VIEWER), "alice")
    };
    let first = spin_on(closures.probe_at(&asked, Revision(5)));
    assert_eq!(first, member(5, alice_views()));
    let banned = question(&file(BANNED), "alice");
    let second = spin_on(closures.probe_at(&banned, Revision(5)));
    assert_eq!(second, not_member(5, None));
    let twice = ["lookup", "readers", "lookup", "readers"];
    assert_eq!(logged(&factory), twice);
    Ok(())
}

#[test]
fn a_revision_is_the_head_unless_it_cannot_be_used() {
    for (head, floor) in [(5, None), (5, Some(5)), (5, Some(4))] {
        let found = spin_on(start(head, Views::default()).revision(floor.map(Revision)));
        assert_eq!(found, Ok(Revision(head)));
    }
    for (head, expected) in unusable_heads() {
        let closures = start_at(head, Views::default(), 100);
        let found = spin_on(closures.revision(Some(Revision(11))));
        assert_eq!(found.err(), expected.err());
    }
}

#[test]
fn an_epoch_is_that_of_the_relation_live_at_the_revision() -> TestResult {
    let history = rules()?.retire_relation(Revision(5), id(FILE, EDITOR));
    let history = declare(history, 8, id(FILE, EDITOR), &Expr::This)?;
    let factory = views(history);
    let closures = start(20, factory.clone());
    let (namespace, editor) = (Name::new("file"), Name::new("editor"));
    for (revision, epoch) in [
        (1, Some(1)),
        (4, Some(1)),
        (5, None),
        (8, Some(8)),
        (9, Some(8)),
    ] {
        let found = spin_on(closures.epoch_at(&namespace, &editor, Revision(revision)));
        assert_eq!(found, Ok(epoch.map(Revision)), "at {revision}");
        assert_eq!(created(&factory).last(), Some(&Revision(revision)));
    }
    assert!(!logged(&factory).contains(&"head"));
    Ok(())
}

fn viewer_epoch(closures: &Started) -> Result<Option<Revision>, CheckError> {
    let (namespace, viewer) = (Name::new("file"), Name::new("viewer"));
    spin_on(closures.epoch_at(&namespace, &viewer, Revision(10)))
}

#[test]
fn a_name_with_no_record_has_no_epoch() -> TestResult {
    let factory = views(rules()?);
    let closures = start(10, factory.clone());
    for (namespace, relation) in [("nowhere", "viewer"), ("file", "nothing")] {
        let (namespace, relation) = (Name::new(namespace), Name::new(relation));
        let found = spin_on(closures.epoch_at(&namespace, &relation, Revision(10)));
        assert_eq!(found, Ok(None));
    }
    assert!(created(&factory).is_empty());
    Ok(())
}

#[test]
fn an_epoch_that_cannot_be_looked_up_is_an_error() -> TestResult {
    let cases = [
        (table().fail(down()), Reason::FailedRead),
        (table().fail(garbled()), Reason::BadData),
        (table().leave_out("file"), Reason::BadData),
        (table().leave_out("viewer"), Reason::BadData),
    ];
    for (names, reason) in cases {
        let closures = start_with(names, Ok(Revision(10)), views(rules()?), 100);
        let expected = CheckError {
            revision: Some(Revision(10)),
            reasons: vec![reason],
        };
        assert_eq!(viewer_epoch(&closures), Err(expected));
    }
    Ok(())
}

#[test]
fn an_epoch_whose_relation_cannot_be_read_is_an_error() -> TestResult {
    for (error, reason) in [(down(), Reason::FailedRead), (garbled(), Reason::BadData)] {
        let mut factory = views(rules()?);
        factory.relation_errors.push((id(FILE, VIEWER), error));
        let expected = CheckError {
            revision: Some(Revision(10)),
            reasons: vec![reason],
        };
        assert_eq!(viewer_epoch(&start(10, factory)), Err(expected));
    }
    Ok(())
}

#[test]
fn an_error_holds_what_the_evaluation_met() -> TestResult {
    let mut factory = views(write(rules()?, 3, &file(VIEWER), "alice"));
    factory.fact_errors.push((file(BANNED), down()));
    let closures = start(10, factory);
    assert_eq!(
        ask(&closures, &file(VIEWER), "alice"),
        error(Some(10), Reason::FailedRead)
    );
    Ok(())
}

#[test]
fn an_error_holds_every_reason() -> TestResult {
    let mut factory = views(rules()?);
    factory.fact_errors.push((file(VIEWER), down()));
    factory.fact_errors.push((file(BANNED), garbled()));
    let met = ask(&start(10, factory), &file(VIEWER), "alice");
    let expected = CheckError {
        revision: Some(Revision(10)),
        reasons: vec![Reason::FailedRead, Reason::BadData],
    };
    assert_eq!(met, Err(expected));
    Ok(())
}

#[test]
fn a_contradictory_subject_says_not_to_retry() -> TestResult {
    let closures = start(10, views(contradictory(rules()?)));
    let found = ask(&closures, &file(VIEWER), "alice");
    assert_eq!(found, error(Some(10), Reason::Contradictory));
    assert!(found.is_err_and(|error| !error.retry()));
    Ok(())
}

#[test]
fn a_passed_limit_is_a_reason() -> TestResult {
    let history = rules()?.write(Revision(3), &file(VIEWER), &Subject::Subjectset(team()));
    let closures = start_at(Ok(Revision(10)), views(history), 0);
    assert_eq!(
        ask(&closures, &file(VIEWER), "alice"),
        error(Some(10), Reason::Limit)
    );
    Ok(())
}

#[test]
fn only_a_failed_read_or_a_floor_ahead_says_to_retry() {
    let cases = [
        (vec![Reason::FailedRead], true),
        (vec![Reason::TokenAhead], true),
        (vec![Reason::BadData], false),
        (vec![Reason::Limit], false),
        (vec![Reason::Contradictory], false),
        (vec![Reason::NotDefined], false),
        (vec![Reason::FailedRead, Reason::BadData], true),
        (vec![Reason::BadData, Reason::Limit], false),
    ];
    for (reasons, retry) in cases {
        let error = CheckError {
            revision: None,
            reasons,
        };
        assert_eq!(error.retry(), retry, "{error}");
    }
}

#[test]
fn an_error_says_what_went_wrong() {
    let cases = [
        (Reason::FailedRead, "a read failed"),
        (Reason::BadData, "a read gave bad data"),
        (
            Reason::TokenAhead,
            "the floor is ahead of the head revision",
        ),
        (Reason::Limit, "the depth limit was passed"),
        (Reason::Contradictory, "the membership is contradictory"),
        (Reason::NotDefined, "a name has no record"),
    ];
    for (reason, text) in cases {
        assert_eq!(reason.to_string(), text);
    }
    let error = CheckError {
        revision: None,
        reasons: vec![Reason::FailedRead, Reason::BadData],
    };
    assert_eq!(
        error.to_string(),
        "no verdict: a read failed, a read gave bad data"
    );
}

#[test]
fn a_request_can_move_between_threads() -> TestResult {
    fn moves<T: Send>(_: &T) {}
    let closures = start(10, views(rules()?));
    let asked = question(&file(VIEWER), "alice");
    moves(&closures.probe(&asked));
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
        let history = history.clone().write(Revision(3), &set, &subject);
        let closures = start(10, views(history));
        let asked = asking(asked_set, asked_subject);
        let found = spin_on(closures.probe(&asked));
        assert_eq!(found, member(10, vec![Fact { set, subject }]));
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
        let closures = start_with(names.clone(), Ok(Revision(10)), views(rules()?), 100);
        assert!(spin_on(closures.probe(&asked)).is_ok());
        assert_eq!(sorted_calls(&names), [call(&held, &resources, &identities)]);
    }
    Ok(())
}

#[test]
fn names_are_looked_up_after_the_head_is_read() -> TestResult {
    let factory = views(rules()?);
    let closures = start(10, factory.clone());
    assert!(ask(&closures, &file(VIEWER), "alice").is_ok());
    assert_eq!(logged(&factory), ["head", "lookup", "readers"]);
    Ok(())
}

#[test]
fn a_lookup_that_fails_is_an_error() -> TestResult {
    let bad = || error(Some(10), Reason::BadData);
    let cases = [
        (table().fail(down()), error(Some(10), Reason::FailedRead)),
        (table().fail(garbled()), bad()),
        (table().leave_out("file"), bad()),
        (table().leave_out("viewer"), bad()),
        (table().leave_out_resource("x"), bad()),
        (table().leave_out_identity("alice"), bad()),
    ];
    for (names, expected) in cases {
        let factory = views(write(rules()?, 3, &file(VIEWER), "alice"));
        let closures = start_with(names, Ok(Revision(10)), factory.clone(), 100);
        assert_eq!(ask(&closures, &file(VIEWER), "alice"), expected);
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
        answered_by_the_lookup(&asked, Some(Reason::NotDefined))?;
    }
    Ok(())
}

#[test]
fn a_recorded_name_with_no_live_relation_has_no_reason() -> TestResult {
    let factory = views(rules()?);
    let names = table().record("reader", NameId(20));
    let closures = start_with(names, Ok(Revision(10)), factory.clone(), 100);
    let asked = asking(named_set("file", "x", "reader"), person("alice"));
    assert_eq!(spin_on(closures.probe(&asked)), not_member(10, None));
    assert_eq!(created(&factory), [Revision(10)]);
    Ok(())
}

#[test]
fn an_identity_is_looked_up_as_one_text() -> TestResult {
    let names = table();
    let history = rules()?.write(Revision(3), &file(VIEWER), &Subject::Subjectset(team()));
    let closures = start_with(names.clone(), Ok(Revision(10)), views(history), 100);
    let found = ask(&closures, &file(VIEWER), "team:eng#member");
    assert_eq!(found, not_member(10, None));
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
    let both = table().record_identity("eng", IdentityId(hash("eng")));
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
        let factory = views(history.clone());
        let closures = start_with(names.clone(), Ok(Revision(10)), factory.clone(), 100);
        let found = spin_on(closures.probe(&asking(asked_set, person(text))));
        assert_eq!(created(&factory).is_empty(), ground.is_none());
        let expected = match ground {
            Some(ground) => member(10, vec![ground]),
            None => not_member(10, None),
        };
        assert_eq!(found, expected);
        let asked = call(&["member", "team"], &[text], &[text]);
        assert_eq!(sorted_calls(&names), [asked]);
    }
    Ok(())
}

fn answered_by_the_lookup(asked: &Question, reason: Option<Reason>) -> TestResult {
    let factory = views(write(rules()?, 3, &file(VIEWER), "alice"));
    let names = table();
    let closures = start_with(names.clone(), Ok(Revision(10)), factory.clone(), 100);
    assert_eq!(spin_on(closures.probe(asked)), not_member(10, reason));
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
        answered_by_the_lookup(&asked, None)?;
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
        answered_by_the_lookup(&asked, Some(Reason::NotDefined))?;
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
    fn a_check_gives_what_the_evaluator_does_at_the_head(
        facts in facts(),
        failures in proptest::collection::vec(
            (proptest::sample::select(subjectsets()), any_error()),
            0..3,
        ),
        head in prop_oneof![8 => Just(Ok(Revision(10))), 1 => any_error().prop_map(Err)],
        floor in proptest::option::of(5u64..15),
    ) {
        let mut history = rules()?;
        for (subjectset, subject) in &facts {
            history = history.write(Revision(2), subjectset, subject);
        }
        let mut factory = views(history);
        factory.fact_errors = failures;
        let closures = start_at(head.clone(), factory.clone(), 100);
        let asked = Question {
            floor: floor.map(Revision),
            ..question(&file(VIEWER), "alice")
        };
        let found = spin_on(closures.probe(&asked));
        let Ok(revision) = head else {
            prop_assert!(found.is_err_and(|error| error.revision.is_none()));
            return Ok(());
        };
        if floor.is_some_and(|floor| floor > revision.0) {
            prop_assert_eq!(found, error(Some(revision.0), Reason::TokenAhead));
            return Ok(());
        }
        let (relations, facts) = factory.readers(revision);
        let evaluated = spin_on(sungma_check::evaluate(
            &relations, &facts, &file(VIEWER), &identity("alice"), DepthLimit(100),
        ));
        match (found, evaluated) {
            (Ok(decision), Ok(verdict)) => {
                let expected = Decision { revision, verdict, reason: None };
                prop_assert_eq!(decision, expected);
            }
            (Err(error), Err(met)) => {
                prop_assert_eq!(error.revision, Some(revision));
                prop_assert_eq!(error.retry(), met.retry());
                let held = |reason| error.reasons.contains(&reason);
                prop_assert_eq!(held(Reason::FailedRead), met.failed_read);
                prop_assert_eq!(held(Reason::BadData), met.bad_data);
                prop_assert_eq!(held(Reason::Limit), met.limit_passed);
                prop_assert_eq!(held(Reason::Contradictory), met.contradictory());
            }
            (found, evaluated) => prop_assert!(false, "{found:?} but {evaluated:?}"),
        }
    }
}
