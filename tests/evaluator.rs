mod common;

use std::{
    collections::{HashMap, HashSet},
    iter,
    sync::{Mutex, MutexGuard, PoisonError},
    thread,
};

use common::{
    BANNED, EDITOR, FILE, MEMBER, OWNER, PARENT, TEAM, TestResult, VIEWER, block_on, down, id,
    identity, resource, set,
};
use proptest::{collection, option, prelude::*, sample::Index, sample::select};
use sungma_check::{
    Bytecode, DepthLimit, EvaluationError, Fact, FactReader, NameId, NamespaceId, ReadError,
    Relation, RelationId, RelationReader, Resource, Revision, Subject, Subjectset, Verdict,
    evaluate,
    testkit::{Expr, History, MemoryReader},
};

type Outcome = Result<Verdict, EvaluationError>;

const FOLDER: NamespaceId = NamespaceId(3);

const Q: NameId = NameId(7);
const AUDITOR: NameId = NameId(9);
const A: NameId = NameId(10);
const B: NameId = NameId(11);
const C: NameId = NameId(12);

const LATEST: u64 = 100;

fn this() -> Expr {
    Expr::This
}

fn computed(name: NameId) -> Expr {
    Expr::Computed(name)
}

fn via(factset: NameId, name: NameId) -> Expr {
    Expr::FactTo { factset, name }
}

fn union(operands: impl Into<Vec<Expr>>) -> Expr {
    Expr::Union(operands.into())
}

fn inter(operands: impl Into<Vec<Expr>>) -> Expr {
    Expr::Intersection(operands.into())
}

fn excl(base: Expr, excluded: Expr) -> Expr {
    Expr::Exclusion(Box::new(base), Box::new(excluded))
}

fn file(relation: NameId) -> Subjectset {
    set(FILE, "x", relation)
}

fn relation_of(set: &Subjectset) -> RelationId {
    id(set.resource.namespace, set.relation)
}

fn team(id: &str) -> Subjectset {
    set(TEAM, id, MEMBER)
}

fn folder(id: &str, relation: NameId) -> Subjectset {
    set(FOLDER, id, relation)
}

fn alice() -> Subject {
    identity("alice")
}

fn bob() -> Subject {
    identity("bob")
}

fn members(of: &Subjectset) -> Subject {
    Subject::Subjectset(of.clone())
}

fn named(namespace: NamespaceId, id: &str) -> Subject {
    Subject::ResourceMember(resource(namespace, id))
}

fn rung(at: u32) -> NameId {
    NameId(20 + at)
}

fn fact(set: &Subjectset, subject: Subject) -> Fact {
    Fact {
        set: set.clone(),
        subject,
    }
}

fn declare(
    history: History,
    at: u64,
    id: RelationId,
    rewrite: &Expr,
) -> Result<History, ReadError> {
    Ok(history.declare(Revision(at), id, Bytecode::new(rewrite.words())?))
}

fn written(history: History, facts: &[(Subjectset, Subject)]) -> History {
    facts.iter().fold(history, |history, (set, subject)| {
        history.write(Revision(2), set, subject)
    })
}

fn team_rules(at: u64) -> Result<History, ReadError> {
    declare(History::default(), at, id(TEAM, MEMBER), &this())
}

fn document_rules() -> Result<History, ReadError> {
    let viewer = excl(
        union([this(), computed(OWNER), via(PARENT, VIEWER)]),
        computed(BANNED),
    );
    let mut history = team_rules(1)?;
    for namespace in [FILE, FOLDER] {
        history = declare(history, 1, id(namespace, VIEWER), &viewer)?;
        for name in [OWNER, BANNED, PARENT] {
            history = declare(history, 1, id(namespace, name), &this())?;
        }
    }
    Ok(history)
}

fn flat_rules(viewer: &Expr) -> Result<History, ReadError> {
    let mut history = declare(History::default(), 1, id(FILE, VIEWER), viewer)?;
    for name in [EDITOR, OWNER, BANNED, PARENT, A, B, C] {
        history = declare(history, 1, id(FILE, name), &this())?;
    }
    history = declare(history, 1, id(FOLDER, Q), &this())?;
    declare(history, 1, id(TEAM, MEMBER), &this())
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
enum Read {
    Relation(RelationId),
    Written(Subjectset),
    Subjectsets(Subjectset),
    Subjects(Subjectset),
}

struct Probe {
    store: MemoryReader,
    failures: HashMap<Read, ReadError>,
    log: Mutex<Vec<Read>>,
}

impl Probe {
    fn new(history: &History) -> Self {
        Self::at(history, LATEST)
    }

    fn at(history: &History, revision: u64) -> Self {
        Self {
            store: MemoryReader::new(history, Revision(revision)),
            failures: HashMap::new(),
            log: Mutex::default(),
        }
    }

    fn failing(mut self, read: Read, error: ReadError) -> Self {
        self.failures.insert(read, error);
        self
    }

    fn losing(mut self, set: &Subjectset) -> Self {
        self.store = self.store.fail_facts(set, down());
        self
    }

    fn log(&self) -> MutexGuard<'_, Vec<Read>> {
        self.log.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn note(&self, read: Read) -> Result<(), ReadError> {
        let failure = self.failures.get(&read).cloned();
        self.log().push(read);
        failure.map_or(Ok(()), Err)
    }

    fn reads(&self) -> Vec<Read> {
        self.log().clone()
    }

    fn check_within(&self, set: &Subjectset, subject: &Subject, limit: u32) -> Outcome {
        self.log().clear();
        block_on(evaluate(self, self, set, subject, DepthLimit(limit)))
    }

    fn check(&self, set: &Subjectset, subject: &Subject) -> Outcome {
        self.check_within(set, subject, DepthLimit::default().0)
    }
}

impl RelationReader for Probe {
    async fn relation(&self, id: RelationId) -> Result<Option<Relation>, ReadError> {
        self.note(Read::Relation(id))?;
        self.store.relation(id).await
    }
}

impl FactReader for Probe {
    async fn subjects(&self, set: &Subjectset) -> Result<Vec<(Subject, Revision)>, ReadError> {
        self.note(Read::Subjects(set.clone()))?;
        self.store.subjects(set).await
    }

    async fn subjectsets(
        &self,
        set: &Subjectset,
    ) -> Result<Vec<(Subjectset, Revision)>, ReadError> {
        self.note(Read::Subjectsets(set.clone()))?;
        self.store.subjectsets(set).await
    }

    async fn written(
        &self,
        set: &Subjectset,
        subject: &Subject,
    ) -> Result<Option<Revision>, ReadError> {
        self.note(Read::Written(set.clone()))?;
        self.store.written(set, subject).await
    }
}

fn is_member(outcome: &Outcome) -> bool {
    matches!(outcome, Ok(Verdict::Member(_)))
}

const NOT_MEMBER: Outcome = Ok(Verdict::NotMember);

const CONTRADICTORY: Outcome = Err(EvaluationError {
    failed_read: false,
    bad_data: false,
    limit_passed: false,
});

const RETRY: Outcome = Err(EvaluationError {
    failed_read: true,
    bad_data: false,
    limit_passed: false,
});

const BAD_DATA: Outcome = Err(EvaluationError {
    failed_read: false,
    bad_data: true,
    limit_passed: false,
});

const LIMIT: Outcome = Err(EvaluationError {
    failed_read: false,
    bad_data: false,
    limit_passed: true,
});

fn grounds(outcome: Outcome) -> HashSet<Fact> {
    match outcome {
        Ok(Verdict::Member(grounds)) => grounds.into_iter().collect(),
        _ => HashSet::new(),
    }
}

fn exactly(facts: impl IntoIterator<Item = Fact>) -> HashSet<Fact> {
    facts.into_iter().collect()
}

#[test]
fn the_check_can_move_between_threads() -> TestResult {
    fn sendable<T: Send>(_: &T) {}
    let probe = Probe::new(&document_rules()?);
    let set = file(VIEWER);
    let subject = alice();
    let check = evaluate(&probe, &probe, &set, &subject, DepthLimit::default());
    sendable(&check);
    assert_eq!(block_on(check), NOT_MEMBER);
    Ok(())
}

#[test]
fn the_default_limit_is_a_hundred_facts() {
    assert_eq!(DepthLimit::default(), DepthLimit(100));
}

#[test]
fn an_error_says_whether_to_retry_and_whether_it_is_contradictory() {
    let cause = |outcome: Outcome| {
        outcome
            .err()
            .map(|error| (error.retry(), error.contradictory()))
    };
    assert_eq!(cause(CONTRADICTORY), Some((false, true)));
    assert_eq!(cause(RETRY), Some((true, false)));
    assert_eq!(cause(BAD_DATA), Some((false, false)));
    assert_eq!(cause(LIMIT), Some((false, false)));
}

#[test]
fn e1_direct_and_derived() -> TestResult {
    let owners = file(OWNER);
    let probe = Probe::new(&written(document_rules()?, &[(owners.clone(), alice())]));
    for set in [file(OWNER), file(VIEWER)] {
        let outcome = probe.check(&set, &alice());
        assert_eq!(grounds(outcome), exactly([fact(&owners, alice())]));
    }
    Ok(())
}

fn engineers() -> [(Subjectset, Subject); 2] {
    [
        (file(VIEWER), members(&team("eng"))),
        (team("eng"), alice()),
    ]
}

#[test]
fn e2_a_subjectset_and_its_members() -> TestResult {
    let probe = Probe::new(&written(document_rules()?, &engineers()));
    let viewed = fact(&file(VIEWER), members(&team("eng")));
    let joined = fact(&team("eng"), alice());
    assert_eq!(
        grounds(probe.check(&file(VIEWER), &alice())),
        exactly([viewed.clone(), joined])
    );
    assert_eq!(
        grounds(probe.check(&file(VIEWER), &members(&team("eng")))),
        exactly([viewed])
    );
    Ok(())
}

#[test]
fn e3_a_subjectset_in_and_one_of_its_members_out() -> TestResult {
    let history = written(document_rules()?, &engineers());
    let history = written(history, &[(team("eng"), bob()), (file(BANNED), bob())]);
    let probe = Probe::new(&history);
    assert_eq!(probe.check(&file(VIEWER), &bob()), NOT_MEMBER);
    assert!(is_member(
        &probe.check(&file(VIEWER), &members(&team("eng")))
    ));
    Ok(())
}

#[test]
fn e4_a_subjectset_on_the_excluded_side() -> TestResult {
    let history = written(document_rules()?, &engineers());
    let history = written(
        history,
        &[(team("eng"), bob()), (file(BANNED), members(&team("eng")))],
    );
    let probe = Probe::new(&history);
    for subject in [members(&team("eng")), alice(), bob()] {
        assert_eq!(probe.check(&file(VIEWER), &subject), NOT_MEMBER);
    }
    Ok(())
}

#[test]
fn e5_a_set_and_itself() -> TestResult {
    let probe = Probe::new(&written(document_rules()?, &engineers()));
    assert_eq!(
        probe.check(&team("eng"), &members(&team("eng"))),
        NOT_MEMBER
    );
    Ok(())
}

#[test]
fn e6_several_paths() -> TestResult {
    let viewers = file(VIEWER);
    let paths = [team("eng"), team("a")];
    let history = paths.iter().fold(document_rules()?, |history, path| {
        written(
            history,
            &[(viewers.clone(), members(path)), (path.clone(), alice())],
        )
    });
    let one = history
        .clone()
        .retire(Revision(10), &viewers, &members(&team("eng")));
    let none = one
        .clone()
        .retire(Revision(20), &viewers, &members(&team("a")));
    assert!(is_member(&Probe::new(&history).check(&viewers, &alice())));
    assert_eq!(
        grounds(Probe::new(&one).check(&viewers, &alice())),
        exactly([
            fact(&viewers, members(&team("a"))),
            fact(&team("a"), alice())
        ])
    );
    assert_eq!(Probe::new(&none).check(&viewers, &alice()), NOT_MEMBER);
    Ok(())
}

#[test]
fn e7_parents_are_read_from_facts() -> TestResult {
    let specs = folder("specs", OWNER);
    let history = written(
        document_rules()?,
        &[
            (file(PARENT), members(&specs)),
            (file(PARENT), identity("carol")),
            (folder("specs", VIEWER), alice()),
            (specs.clone(), named(FOLDER, "other")),
            (folder("other", VIEWER), identity("dave")),
        ],
    );
    let probe = Probe::new(&history);
    assert!(is_member(&probe.check(&file(VIEWER), &alice())));
    assert!(is_member(
        &probe.check(&file(PARENT), &named(FOLDER, "other"))
    ));
    assert_eq!(probe.check(&file(VIEWER), &identity("dave")), NOT_MEMBER);
    assert_eq!(probe.check(&file(VIEWER), &identity("carol")), NOT_MEMBER);
    let retired = history.retire_relation(Revision(10), id(FOLDER, OWNER));
    assert_eq!(
        Probe::new(&retired).check(&file(VIEWER), &alice()),
        NOT_MEMBER
    );
    Ok(())
}

#[test]
fn e8_nested_exclusions() -> TestResult {
    let facts: Vec<_> = [
        ("alice", vec![A, B, C]),
        ("bob", vec![A, B]),
        ("carol", vec![A, C]),
        ("dave", vec![A]),
    ]
    .into_iter()
    .flat_map(|(who, names)| names.into_iter().map(|name| (file(name), identity(who))))
    .collect();
    let [a, b, c] = [A, B, C].map(computed);
    let left = excl(excl(a.clone(), b.clone()), c.clone());
    let right = excl(a, excl(b, c));
    for (viewer, expected) in [
        (left, [false, false, false, true]),
        (right, [true, false, true, true]),
    ] {
        let probe = Probe::new(&written(flat_rules(&viewer)?, &facts));
        let found = ["alice", "bob", "carol", "dave"]
            .map(|who| is_member(&probe.check(&file(VIEWER), &identity(who))));
        assert_eq!(found, expected);
    }
    Ok(())
}

#[test]
fn e9_no_live_relation() -> TestResult {
    let history = written(document_rules()?, &[(file(OWNER), alice())]);
    let retired = history.retire_relation(Revision(10), id(FILE, OWNER));
    let probe = Probe::new(&retired);
    assert_eq!(probe.check(&file(OWNER), &alice()), NOT_MEMBER);
    assert_eq!(probe.check(&file(NameId(99)), &alice()), NOT_MEMBER);
    Ok(())
}

#[test]
fn e10_no_live_relation_on_the_excluded_side() -> TestResult {
    let history = written(
        document_rules()?,
        &[
            (file(VIEWER), bob()),
            (file(BANNED), members(&team("eng"))),
            (team("eng"), bob()),
        ],
    );
    let viewers = file(VIEWER);
    assert_eq!(Probe::new(&history).check(&viewers, &bob()), NOT_MEMBER);
    let retired = history.retire_relation(Revision(10), id(TEAM, MEMBER));
    assert!(is_member(&Probe::new(&retired).check(&viewers, &bob())));

    let through_parent = excl(this(), via(PARENT, NameId(99)));
    let history = written(
        flat_rules(&through_parent)?,
        &[
            (viewers.clone(), bob()),
            (file(PARENT), named(FOLDER, "specs")),
        ],
    );
    assert!(is_member(&Probe::new(&history).check(&viewers, &bob())));
    Ok(())
}

#[test]
fn e11_before_the_first_write() {
    let probe = Probe::new(&History::default());
    assert_eq!(probe.check(&file(VIEWER), &alice()), NOT_MEMBER);
}

fn ring() -> [(Subjectset, Subject); 2] {
    [
        (team("a"), members(&team("b"))),
        (team("b"), members(&team("a"))),
    ]
}

#[test]
fn e12_subjectsets_in_a_ring() -> TestResult {
    let history = written(document_rules()?, &ring());
    let probe = Probe::new(&history);
    for set in [team("a"), team("b")] {
        assert_eq!(probe.check(&set, &alice()), NOT_MEMBER);
        assert!(is_member(&probe.check(&set, &members(&set))));
    }
    let probe = Probe::new(&written(history, &[(team("b"), alice())]));
    assert_eq!(
        grounds(probe.check(&team("a"), &alice())),
        exactly([
            fact(&team("a"), members(&team("b"))),
            fact(&team("b"), alice())
        ])
    );
    assert!(is_member(&probe.check(&team("b"), &alice())));
    Ok(())
}

#[test]
fn e13_folders_in_a_ring() -> TestResult {
    let history = written(
        document_rules()?,
        &[
            (folder("a", PARENT), named(FOLDER, "b")),
            (folder("b", PARENT), named(FOLDER, "a")),
        ],
    );
    let probe = Probe::new(&history);
    assert_eq!(probe.check(&folder("a", VIEWER), &alice()), NOT_MEMBER);
    let probe = Probe::new(&written(history, &[(folder("b", VIEWER), alice())]));
    assert!(is_member(&probe.check(&folder("a", VIEWER), &alice())));
    Ok(())
}

#[test]
fn e14_a_ring_on_the_excluded_side() -> TestResult {
    let history = written(document_rules()?, &ring());
    let history = written(
        history,
        &[(file(BANNED), members(&team("a"))), (file(VIEWER), alice())],
    );
    let probe = Probe::new(&history);
    assert!(is_member(&probe.check(&file(VIEWER), &alice())));

    let looped = written(
        flat_rules(&owner_not_banned())?,
        &[
            (file(OWNER), alice()),
            (file(BANNED), members(&file(BANNED))),
        ],
    );
    let probe = Probe::new(&looped);
    assert!(is_member(&probe.check(&file(VIEWER), &alice())));
    Ok(())
}

fn contradiction() -> Result<History, ReadError> {
    Ok(written(
        document_rules()?,
        &[
            (file(VIEWER), alice()),
            (file(BANNED), members(&file(VIEWER))),
        ],
    ))
}

#[test]
fn e15_a_cycle_through_an_exclusion() -> TestResult {
    let probe = Probe::new(&contradiction()?);
    assert_eq!(probe.check(&file(VIEWER), &alice()), CONTRADICTORY);
    assert_eq!(probe.check(&file(BANNED), &alice()), CONTRADICTORY);
    Ok(())
}

#[test]
fn e16_the_same_facts_another_subject() -> TestResult {
    let probe = Probe::new(&contradiction()?);
    assert_eq!(probe.check(&file(VIEWER), &bob()), NOT_MEMBER);
    Ok(())
}

#[test]
fn e26_a_cycle_through_an_exclusion_that_a_fact_settles() -> TestResult {
    let probe = Probe::new(&written(contradiction()?, &[(file(BANNED), alice())]));
    assert_eq!(probe.check(&file(VIEWER), &alice()), NOT_MEMBER);
    assert!(is_member(&probe.check(&file(BANNED), &alice())));
    Ok(())
}

#[test]
fn e17_the_ends_of_a_span() -> TestResult {
    let viewers = file(VIEWER);
    let history = document_rules()?
        .write(Revision(10), &viewers, &alice())
        .retire(Revision(20), &viewers, &alice())
        .retire(Revision(10), &viewers, &bob())
        .write(Revision(10), &viewers, &bob());
    for (revision, stored) in [(9, false), (10, true), (19, true), (20, false)] {
        let probe = Probe::at(&history, revision);
        assert_eq!(is_member(&probe.check(&viewers, &alice())), stored);
    }
    assert_eq!(Probe::at(&history, 10).check(&viewers, &bob()), NOT_MEMBER);
    Ok(())
}

enum Member {
    Retired,
    Unread,
    Since(u64),
}

fn judging(
    viewer: &Expr,
    member: Member,
    facts: &[(Subjectset, Subject, u64)],
) -> Result<Probe, ReadError> {
    let relation = id(TEAM, MEMBER);
    let mut history = flat_rules(viewer)?.retire_relation(Revision(1), relation);
    if let Member::Since(epoch) = member {
        history = declare(history, epoch, relation, &this())?;
    }
    for (set, subject, at) in facts {
        history = history.write(Revision(*at), set, subject);
    }
    let probe = Probe::new(&history);
    Ok(match member {
        Member::Unread => probe.failing(Read::Relation(relation), down()),
        Member::Retired | Member::Since(_) => probe,
    })
}

#[test]
fn e18_a_retired_relation_and_a_later_one_of_the_same_name() -> TestResult {
    let eng = team("eng");
    let history = team_rules(5)?
        .write(Revision(12), &eng, &alice())
        .retire_relation(Revision(20), id(TEAM, MEMBER));
    let history = declare(history, 30, id(TEAM, MEMBER), &this())?;
    for (revision, counts) in [(15, true), (25, false), (35, false)] {
        let probe = Probe::at(&history, revision);
        assert_eq!(is_member(&probe.check(&eng, &alice())), counts);
    }
    Ok(())
}

#[test]
fn e19_two_moments_in_one_check() -> TestResult {
    let eng = team("eng");
    let history = written(document_rules()?, &[(eng.clone(), alice())])
        .retire(Revision(10), &eng, &alice())
        .write(Revision(11), &file(VIEWER), &members(&eng));
    let probe = Probe::at(&history, 11);
    assert_eq!(probe.check(&file(VIEWER), &alice()), NOT_MEMBER);
    Ok(())
}

#[test]
fn e22_a_write_during_a_check() -> TestResult {
    let history = document_rules()?.write(Revision(11), &file(VIEWER), &alice());
    let probe = Probe::at(&history, 10);
    assert_eq!(probe.check(&file(VIEWER), &alice()), NOT_MEMBER);
    Ok(())
}

#[test]
fn e23_a_failed_read_that_does_not_matter() -> TestResult {
    let [editors, owners, banned] = [computed(EDITOR), computed(OWNER), computed(BANNED)];
    let facts = [(file(OWNER), alice()), (file(BANNED), alice())];
    let lost = |viewer: &Expr, subject: &Subject| -> Result<Outcome, ReadError> {
        let history = written(flat_rules(viewer)?, &facts);
        Ok(Probe::new(&history)
            .losing(&file(EDITOR))
            .check(&file(VIEWER), subject))
    };
    let either = union([editors.clone(), owners.clone()]);
    let both = inter([editors.clone(), owners]);
    let unbanned = excl(editors, banned);
    assert!(is_member(&lost(&either, &alice())?));
    assert_eq!(lost(&both, &bob())?, NOT_MEMBER);
    assert_eq!(lost(&unbanned, &alice())?, NOT_MEMBER);
    Ok(())
}

fn owner_not_banned() -> Expr {
    excl(computed(OWNER), computed(BANNED))
}

#[test]
fn e24_a_failed_read_that_does() -> TestResult {
    let history = written(flat_rules(&owner_not_banned())?, &[(file(OWNER), alice())]);
    let probe = Probe::new(&history).losing(&file(BANNED));
    assert_eq!(probe.check(&file(VIEWER), &alice()), RETRY);
    Ok(())
}

fn chain() -> [(Subjectset, Subject); 3] {
    [
        (team("eng"), members(&team("a"))),
        (team("a"), members(&team("b"))),
        (team("b"), alice()),
    ]
}

#[test]
fn e25_a_limit_passed() -> TestResult {
    let probe = Probe::new(&written(document_rules()?, &chain()));
    assert_eq!(probe.check_within(&team("eng"), &alice(), 1), LIMIT);
    assert!(is_member(&probe.check_within(&team("eng"), &alice(), 2)));
    Ok(())
}

#[test]
fn a_step_to_another_relation_of_the_same_resource_is_not_counted() -> TestResult {
    let history = written(flat_rules(&computed(OWNER))?, &[(file(OWNER), alice())]);
    let probe = Probe::new(&history);
    assert!(is_member(&probe.check_within(&file(VIEWER), &alice(), 0)));
    Ok(())
}

#[test]
fn a_parent_is_a_fact_followed() -> TestResult {
    let history = written(
        document_rules()?,
        &[
            (file(PARENT), named(FOLDER, "specs")),
            (folder("specs", VIEWER), alice()),
        ],
    );
    let probe = Probe::new(&history);
    assert_eq!(probe.check_within(&file(VIEWER), &alice(), 0), LIMIT);
    assert!(is_member(&probe.check_within(&file(VIEWER), &alice(), 1)));
    Ok(())
}

#[test]
fn an_error_holds_every_kind_of_trouble_met() -> TestResult {
    let viewer = union([computed(EDITOR), computed(OWNER), this()]);
    let history = written(
        flat_rules(&viewer)?,
        &[(file(VIEWER), members(&team("eng")))],
    );
    let probe = Probe::new(&history)
        .failing(
            Read::Relation(id(FILE, EDITOR)),
            ReadError::Failed("".into()),
        )
        .failing(
            Read::Relation(id(FILE, OWNER)),
            ReadError::BadData("".into()),
        );
    let met = EvaluationError {
        failed_read: true,
        bad_data: true,
        limit_passed: false,
    };
    assert_eq!(probe.check(&file(VIEWER), &alice()), Err(met));
    assert_eq!(
        probe.check_within(&file(VIEWER), &alice(), 0),
        Err(EvaluationError {
            limit_passed: true,
            ..met
        })
    );
    Ok(())
}

#[test]
fn bad_data_gives_an_error_that_says_not_to_retry() -> TestResult {
    let history = written(flat_rules(&this())?, &[]);
    let bad = || ReadError::BadData("no revision".into());
    let probe = Probe::new(&history)
        .failing(Read::Written(file(VIEWER)), bad())
        .failing(Read::Subjects(file(VIEWER)), bad());
    assert_eq!(probe.check(&file(VIEWER), &alice()), BAD_DATA);
    Ok(())
}

#[test]
fn e29_a_subject_whose_relation_is_retired() -> TestResult {
    let eng = members(&team("eng"));
    let dave = identity("dave");
    for (again, counts) in [(12, false), (36, true)] {
        let probe = judging(
            &this(),
            Member::Since(30),
            &[
                (file(VIEWER), eng.clone(), again),
                (team("eng"), dave.clone(), 31),
            ],
        )?;
        for subject in [&dave, &eng] {
            assert_eq!(is_member(&probe.check(&file(VIEWER), subject)), counts);
        }
    }
    for (again, counts) in [(12, true), (36, false)] {
        let probe = judging(
            &owner_not_banned(),
            Member::Since(30),
            &[
                (file(OWNER), dave.clone(), 12),
                (file(BANNED), eng.clone(), again),
                (team("eng"), dave.clone(), 31),
            ],
        )?;
        assert_eq!(is_member(&probe.check(&file(VIEWER), &dave)), counts);
    }
    Ok(())
}

#[test]
fn a_fact_written_at_the_epoch_of_its_relation_counts() -> TestResult {
    let eng = members(&team("eng"));
    for (at, counts) in [(29, false), (30, true)] {
        let probe = judging(
            &this(),
            Member::Since(30),
            &[(file(VIEWER), eng.clone(), at)],
        )?;
        assert_eq!(is_member(&probe.check(&file(VIEWER), &eng)), counts);
    }
    Ok(())
}

#[test]
fn e30_a_parents_namespace_is_retired() -> TestResult {
    let history = document_rules()?
        .write(Revision(12), &file(PARENT), &named(FOLDER, "specs"))
        .write(Revision(12), &folder("specs", VIEWER), &alice());
    let retired = [VIEWER, OWNER, BANNED, PARENT]
        .into_iter()
        .fold(history, |history, name| {
            history.retire_relation(Revision(20), id(FOLDER, name))
        });
    let again = declare(retired, 30, id(FOLDER, VIEWER), &this())?.write(
        Revision(31),
        &folder("specs", VIEWER),
        &bob(),
    );
    assert!(is_member(
        &Probe::at(&again, 15).check(&file(VIEWER), &alice())
    ));
    assert_eq!(
        Probe::at(&again, 25).check(&file(VIEWER), &alice()),
        NOT_MEMBER
    );
    assert!(is_member(
        &Probe::at(&again, 35).check(&file(VIEWER), &bob())
    ));
    assert_eq!(
        Probe::at(&again, 35).check(&file(VIEWER), &alice()),
        NOT_MEMBER
    );
    Ok(())
}

#[test]
fn e32_this_removed_and_brought_back() -> TestResult {
    let viewer = id(FILE, VIEWER);
    let mallory = identity("mallory");
    let history = flat_rules(&this())?.write(Revision(12), &file(VIEWER), &mallory);
    let history = declare(history, 20, viewer, &computed(OWNER))?;
    let history = declare(history, 30, viewer, &union([this(), computed(OWNER)]))?;
    for (revision, counts) in [(15, true), (25, false), (35, true)] {
        let probe = Probe::at(&history, revision);
        assert_eq!(is_member(&probe.check(&file(VIEWER), &mallory)), counts);
    }
    Ok(())
}

#[test]
fn e33_a_write_that_is_stored_late() -> TestResult {
    let eng = team("eng");
    let history = written(document_rules()?, &[(eng.clone(), bob())])
        .write(Revision(7), &file(VIEWER), &members(&eng))
        .retire(Revision(5), &eng, &bob());
    for _ in 0..2 {
        let probe = Probe::at(&history, 7);
        assert_eq!(probe.check(&file(VIEWER), &bob()), NOT_MEMBER);
    }
    Ok(())
}

#[test]
fn e34_two_writes_at_one_revision() -> TestResult {
    let history = document_rules()?
        .write(Revision(7), &file(VIEWER), &members(&team("eng")))
        .write(Revision(7), &team("eng"), &alice());
    let probe = Probe::at(&history, 7);
    assert!(is_member(&probe.check(&file(VIEWER), &alice())));
    Ok(())
}

#[test]
fn e35_a_failed_read_that_could_not_matter() -> TestResult {
    let history = written(
        flat_rules(&excl(this(), via(PARENT, NameId(99))))?,
        &[(file(VIEWER), alice())],
    );
    let probe = Probe::new(&history).losing(&file(PARENT));
    assert_eq!(probe.check(&file(VIEWER), &alice()), RETRY);
    Ok(())
}

#[test]
fn e36_a_failed_read_that_only_seems_not_to_matter() -> TestResult {
    let viewer = union([computed(EDITOR), excl(computed(OWNER), computed(EDITOR))]);
    let history = written(flat_rules(&viewer)?, &[(file(OWNER), alice())]);
    let lost = Probe::new(&history).losing(&file(EDITOR));
    assert_eq!(lost.check(&file(VIEWER), &alice()), RETRY);
    let looped = written(history, &[(file(EDITOR), members(&file(VIEWER)))]);
    assert_eq!(
        Probe::new(&looped).check(&file(VIEWER), &alice()),
        CONTRADICTORY
    );
    Ok(())
}

#[test]
fn e37_a_fact_stored_before_its_relation() -> TestResult {
    let history = History::default().write(Revision(7), &team("eng"), &alice());
    let history = declare(history, 5, id(TEAM, MEMBER), &this())?;
    let probe = Probe::at(&history, 7);
    assert!(is_member(&probe.check(&team("eng"), &alice())));
    Ok(())
}

#[test]
fn e38_a_member_with_no_grounds_to_cite() -> TestResult {
    let parent = via(PARENT, Q);
    let viewer = union([
        excl(computed(EDITOR), parent.clone()),
        inter([computed(OWNER), parent]),
    ]);
    let facts = [
        (file(EDITOR), alice()),
        (file(OWNER), alice()),
        (folder("specs", Q), alice()),
    ];
    let history = written(flat_rules(&viewer)?, &facts);
    let lost = Probe::new(&history).losing(&file(PARENT));
    assert_eq!(lost.check(&file(VIEWER), &alice()), RETRY);
    let led = written(history, &[(file(PARENT), named(FOLDER, "specs"))]);
    let outcome = Probe::new(&led).check(&file(VIEWER), &alice());
    assert!(grounds(outcome).contains(&fact(&file(PARENT), named(FOLDER, "specs"))));
    Ok(())
}

#[test]
fn e39_a_retirement_stored_late() -> TestResult {
    let eng = team("eng");
    let history = document_rules()?
        .write(Revision(12), &file(VIEWER), &members(&eng))
        .write(Revision(31), &eng, &identity("mallory"))
        .retire_relation(Revision(20), id(TEAM, MEMBER));
    let history = declare(history, 30, id(TEAM, MEMBER), &this())?;
    let probe = Probe::at(&history, 35);
    assert_eq!(probe.check(&file(VIEWER), &identity("mallory")), NOT_MEMBER);
    Ok(())
}

#[test]
fn a_fact_that_cannot_be_judged_is_still_followed() -> TestResult {
    let probe = judging(
        &this(),
        Member::Unread,
        &[(file(VIEWER), members(&team("eng")), 12)],
    )?;
    assert_eq!(probe.check(&file(VIEWER), &members(&team("eng"))), RETRY);
    Ok(())
}

#[test]
fn an_unread_relation_on_both_sides_of_an_exclusion() -> TestResult {
    let eng = members(&team("eng"));
    let facts = [
        (file(OWNER), eng.clone(), 30),
        (file(BANNED), eng.clone(), 12),
    ];
    let viewer = owner_not_banned();
    let check = |member| -> Result<Outcome, ReadError> {
        Ok(judging(&viewer, member, &facts)?.check(&file(VIEWER), &eng))
    };
    assert_eq!(check(Member::Unread)?, RETRY);
    assert!(is_member(&check(Member::Since(20))?));
    assert_eq!(check(Member::Since(10))?, NOT_MEMBER);
    assert_eq!(check(Member::Retired)?, NOT_MEMBER);
    Ok(())
}

#[test]
fn an_orphaned_fact_beside_a_live_one() -> TestResult {
    let eng = members(&team("eng"));
    let probe = judging(
        &this(),
        Member::Retired,
        &[(file(VIEWER), alice(), 12), (file(VIEWER), eng.clone(), 12)],
    )?;
    assert_eq!(
        grounds(probe.check(&file(VIEWER), &alice())),
        exactly([fact(&file(VIEWER), alice())])
    );
    assert_eq!(
        probe.reads(),
        [
            Read::Relation(id(FILE, VIEWER)),
            Read::Written(file(VIEWER))
        ]
    );
    assert_eq!(probe.check(&file(VIEWER), &eng), NOT_MEMBER);
    Ok(())
}

#[test]
fn a_known_fact_beside_an_unjudged_one() -> TestResult {
    let probe = judging(
        &this(),
        Member::Unread,
        &[
            (file(VIEWER), alice(), 12),
            (file(VIEWER), members(&team("eng")), 12),
        ],
    )?;
    assert_eq!(
        grounds(probe.check(&file(VIEWER), &alice())),
        exactly([fact(&file(VIEWER), alice())])
    );
    assert_eq!(probe.check(&file(VIEWER), &bob()), RETRY);
    Ok(())
}

#[test]
fn a_parent_fact_is_judged_by_every_relation_it_refers_to() -> TestResult {
    let owners = folder("specs", OWNER);
    let check = |epoch: Option<u64>, lost: bool| -> Result<Outcome, ReadError> {
        let mut history = flat_rules(&via(PARENT, Q))?
            .write(Revision(12), &file(PARENT), &members(&owners))
            .write(Revision(12), &folder("specs", Q), &alice());
        if let Some(epoch) = epoch {
            history = declare(history, epoch, id(FOLDER, OWNER), &this())?;
        }
        let probe = Probe::new(&history);
        let probe = if lost {
            probe.failing(Read::Relation(id(FOLDER, OWNER)), down())
        } else {
            probe
        };
        Ok(probe.check(&file(VIEWER), &alice()))
    };
    assert!(is_member(&check(Some(10), false)?));
    assert_eq!(check(None, false)?, NOT_MEMBER);
    assert_eq!(check(Some(30), false)?, NOT_MEMBER);
    assert_eq!(check(Some(10), true)?, RETRY);
    Ok(())
}

#[test]
fn a_union_an_intersection_and_an_exclusion_stop_early() -> TestResult {
    let reads = |viewer: &Expr, facts: &[(Subjectset, Subject)]| -> Result<_, ReadError> {
        let probe = Probe::new(&written(flat_rules(viewer)?, facts));
        let _ = probe.check(&file(VIEWER), &alice());
        Ok(probe.reads())
    };
    let either = union([computed(EDITOR), computed(OWNER)]);
    assert_eq!(
        reads(&either, &[(file(EDITOR), alice())])?,
        [
            Read::Relation(id(FILE, VIEWER)),
            Read::Relation(id(FILE, EDITOR)),
            Read::Written(file(EDITOR)),
        ]
    );
    let owner_only = [
        Read::Relation(id(FILE, VIEWER)),
        Read::Relation(id(FILE, OWNER)),
        Read::Written(file(OWNER)),
        Read::Subjectsets(file(OWNER)),
    ];
    let both = inter([computed(OWNER), computed(EDITOR)]);
    assert_eq!(reads(&both, &[])?, owner_only);
    assert_eq!(reads(&owner_not_banned(), &[])?, owner_only);
    Ok(())
}

#[test]
fn what_stops_early_is_passed_over_and_what_follows_is_still_read() -> TestResult {
    let [a, b, c] = [A, B, C].map(computed);
    let skipped = union([a.clone(), inter([b.clone(), excl(c.clone(), b.clone())])]);
    let viewer = inter([
        union([a.clone(), skipped]),
        excl(inter([b.clone(), c.clone()]), a.clone()),
    ]);
    let history = written(flat_rules(&viewer)?, &[(file(A), alice())]);
    let probe = Probe::new(&history);
    assert_eq!(probe.check(&file(VIEWER), &alice()), NOT_MEMBER);
    assert_eq!(
        probe.reads(),
        [
            Read::Relation(id(FILE, VIEWER)),
            Read::Relation(id(FILE, A)),
            Read::Written(file(A)),
            Read::Relation(id(FILE, B)),
            Read::Written(file(B)),
            Read::Subjectsets(file(B)),
        ]
    );
    let after_exclusion = union([excl(b, inter([a.clone(), c])), a]);
    let history = written(flat_rules(&after_exclusion)?, &[(file(A), alice())]);
    assert!(is_member(
        &Probe::new(&history).check(&file(VIEWER), &alice())
    ));
    Ok(())
}

#[test]
fn a_member_already_found_stops_a_union_when_met_again() -> TestResult {
    let [a, b] = [A, B].map(computed);
    let viewer = inter([a.clone(), union([a, b])]);
    let history = written(flat_rules(&viewer)?, &[(file(A), alice())]);
    let probe = Probe::new(&history);
    assert!(is_member(&probe.check(&file(VIEWER), &alice())));
    assert!(!probe.reads().contains(&Read::Relation(id(FILE, B))));
    Ok(())
}

#[test]
fn an_answer_that_is_certain_stops_what_surrounds_it() -> TestResult {
    let [a, b, c, unread] = [A, B, C, EDITOR].map(computed);
    let both = union([inter([a.clone(), b]), unread.clone()]);
    let neither = inter([a.clone(), c.clone(), unread.clone()]);
    let kept = union([excl(a.clone(), c), unread.clone()]);
    let removed = inter([excl(a.clone(), a), unread]);
    for (viewer, member) in [
        (both, true),
        (neither, false),
        (kept, true),
        (removed, false),
    ] {
        let facts = [(file(A), alice()), (file(B), alice())];
        let probe = Probe::new(&written(flat_rules(&viewer)?, &facts));
        assert_eq!(is_member(&probe.check(&file(VIEWER), &alice())), member);
        assert!(!probe.reads().contains(&Read::Relation(id(FILE, EDITOR))));
    }
    Ok(())
}

#[test]
fn a_tower_of_exclusions_in_one_loop_is_settled_rung_by_rung() -> TestResult {
    const TOP: u32 = 8;
    let tied = inter([computed(rung(TOP)), computed(OWNER)]);
    let ground = union([computed(rung(0)), tied]);
    let mut history = flat_rules(&this())?;
    history = declare(history, 1, id(FILE, rung(0)), &ground)?;
    for at in 1..=TOP {
        let above = excl(this(), computed(rung(at - 1)));
        history = declare(history, 1, id(FILE, rung(at)), &above)?;
        history = history.write(Revision(2), &file(rung(at)), &alice());
    }
    let probe = Probe::new(&history);
    for at in 1..=TOP {
        let outcome = probe.check(&file(rung(at)), &alice());
        assert_eq!(is_member(&outcome), at % 2 == 1);
        assert!(outcome.is_ok());
    }
    Ok(())
}

#[test]
fn a_subject_that_cannot_be_looked_up_may_be_found_among_the_subjectsets() -> TestResult {
    let eng = members(&team("eng"));
    let history = written(document_rules()?, &[(team("a"), members(&team("b")))]);
    let history = written(history, &[(team("b"), alice())]);
    let lost = |subject: &Subject| {
        Probe::new(&history)
            .failing(Read::Written(team("a")), down())
            .failing(Read::Subjects(team("a")), down())
            .check(&team("a"), subject)
    };
    assert!(is_member(&lost(&alice())));
    assert!(is_member(&lost(&members(&team("b")))));
    assert_eq!(lost(&bob()), RETRY);
    assert_eq!(lost(&named(FOLDER, "specs")), RETRY);
    assert_eq!(lost(&eng), NOT_MEMBER);
    Ok(())
}

#[test]
fn a_failed_list_of_subjectsets_leaves_only_the_direct_answer() -> TestResult {
    let probe = Probe::new(&written(document_rules()?, &chain()))
        .failing(Read::Subjectsets(team("eng")), down())
        .failing(Read::Subjects(team("eng")), down());
    assert!(is_member(&probe.check(&team("eng"), &members(&team("a")))));
    assert_eq!(probe.check(&team("eng"), &alice()), RETRY);
    Ok(())
}

#[test]
fn a_failed_list_of_subjects_leaves_only_the_parents_unknown() -> TestResult {
    let history = written(
        document_rules()?,
        &[
            (file(PARENT), named(FOLDER, "specs")),
            (folder("specs", VIEWER), alice()),
            (file(OWNER), bob()),
        ],
    );
    let probe = Probe::new(&history).failing(Read::Subjects(file(PARENT)), down());
    assert_eq!(probe.check(&file(VIEWER), &alice()), RETRY);
    assert!(is_member(&probe.check(&file(VIEWER), &bob())));
    assert_eq!(probe.check(&file(PARENT), &alice()), NOT_MEMBER);
    Ok(())
}

#[test]
fn a_list_of_every_subject_stands_in_for_a_lost_read_of_this() -> TestResult {
    let history = written(document_rules()?, &chain());
    for lost in [
        vec![Read::Written(team("eng"))],
        vec![Read::Subjectsets(team("eng"))],
        vec![Read::Written(team("eng")), Read::Subjectsets(team("eng"))],
    ] {
        let probe = lost.into_iter().fold(Probe::new(&history), |probe, read| {
            probe.failing(read, down())
        });
        assert!(is_member(&probe.check(&team("eng"), &alice())));
        assert_eq!(probe.check(&team("eng"), &bob()), NOT_MEMBER);
        assert!(probe.reads().contains(&Read::Subjects(team("eng"))));
    }
    Ok(())
}

#[test]
fn a_lost_read_of_one_subjectset_is_made_up_from_the_subjectsets() -> TestResult {
    let history = written(document_rules()?, &chain());
    let probe = Probe::new(&history).failing(Read::Written(team("a")), down());
    for (asked, expected) in [(team("b"), true), (team("c"), false)] {
        let outcome = probe.check(&team("a"), &members(&asked));
        assert_eq!(is_member(&outcome), expected);
        assert!(expected || outcome == NOT_MEMBER);
        assert!(probe.reads().contains(&Read::Subjectsets(team("a"))));
        assert!(!probe.reads().contains(&Read::Subjects(team("a"))));
    }
    Ok(())
}

#[test]
fn an_asked_subjectset_is_looked_up_in_the_subjectsets_already_read() -> TestResult {
    let parents = file(PARENT);
    let history = written(
        flat_rules(&union([via(PARENT, Q), computed(PARENT)]))?,
        &[(parents.clone(), members(&team("eng")))],
    );
    let probe = Probe::new(&history).failing(Read::Subjects(parents.clone()), down());
    let outcome = probe.check_within(&file(VIEWER), &members(&team("eng")), 100);
    assert!(matches!(outcome, Ok(Verdict::Member(_))), "{outcome:?}");
    assert!(!probe.reads().contains(&Read::Written(parents)));
    Ok(())
}

#[test]
fn an_error_says_every_reason_it_met() {
    let none = EvaluationError::default();
    let all = EvaluationError {
        failed_read: true,
        bad_data: true,
        limit_passed: true,
    };
    assert_eq!(
        none.to_string(),
        "no verdict: the membership is contradictory"
    );
    assert_eq!(
        all.to_string(),
        "no verdict: a read failed, a read gave bad data, the depth limit was passed"
    );
}

#[test]
fn a_subjectset_met_by_both_kinds_of_operator_answers_alike_in_either_order() -> TestResult {
    let parents = file(PARENT);
    let docs = folder("docs", OWNER);
    let mut history = written(
        flat_rules(&union([computed(PARENT), via(PARENT, Q)]))?,
        &[
            (parents.clone(), identity("alice")),
            (parents.clone(), members(&team("eng"))),
            (parents.clone(), named(FOLDER, "specs")),
            (parents.clone(), members(&docs)),
            (team("eng"), bob()),
            (folder("specs", Q), identity("carol")),
            (folder("docs", Q), identity("dave")),
        ],
    );
    history = declare(history, 1, id(FOLDER, OWNER), &this())?;
    let reversed = declare(
        history.clone(),
        2,
        id(FILE, VIEWER),
        &union([via(PARENT, Q), computed(PARENT)]),
    )?;

    let written_read = Read::Written(parents.clone());
    let sets_read = Read::Subjectsets(parents.clone());
    let all_read = Read::Subjects(parents.clone());
    let losses = [
        vec![],
        vec![written_read.clone()],
        vec![sets_read.clone()],
        vec![all_read.clone()],
        vec![written_read.clone(), sets_read.clone()],
        vec![written_read.clone(), all_read.clone()],
        vec![sets_read.clone(), all_read.clone()],
    ];
    let cases = [
        (alice(), vec![vec![&written_read, &all_read]]),
        (bob(), vec![vec![&sets_read, &all_read]]),
        (identity("carol"), vec![vec![&all_read]]),
        (identity("dave"), vec![vec![&sets_read, &all_read]]),
        (named(FOLDER, "specs"), vec![vec![&written_read, &all_read]]),
        (members(&team("eng")), vec![]),
    ];
    for history in [&history, &reversed] {
        for lost in &losses {
            let probe = lost.iter().fold(Probe::new(history), |probe, read| {
                probe.failing(read.clone(), down())
            });
            for (asked, hidden_by) in &cases {
                let outcome = probe.check(&file(VIEWER), asked);
                let hidden = hidden_by
                    .iter()
                    .any(|needed| needed.iter().all(|read| lost.contains(read)));
                if hidden {
                    assert_eq!(outcome, RETRY, "{asked:?} without {lost:?}");
                } else {
                    assert!(is_member(&outcome), "{asked:?} without {lost:?}");
                }
                let reads = probe.reads();
                assert_eq!(reads.len(), reads.iter().collect::<HashSet<_>>().len());
            }
        }
    }
    Ok(())
}

#[test]
fn a_parent_among_the_facts_read_one_by_one_is_followed() -> TestResult {
    let specs = folder("specs", VIEWER);
    let history = written(
        flat_rules(&via(PARENT, Q))?,
        &[
            (file(PARENT), members(&folder("specs", OWNER))),
            (folder("specs", Q), members(&folder("specs", OWNER))),
            (folder("specs", Q), named(FOLDER, "specs")),
            (folder("specs", Q), alice()),
        ],
    );
    let history = declare(history, 1, id(FOLDER, OWNER), &this())?;
    let probe = Probe::new(&history).failing(Read::Subjects(file(PARENT)), down());
    assert!(is_member(&probe.check(&file(VIEWER), &alice())));
    assert_eq!(probe.check(&file(VIEWER), &bob()), RETRY);
    assert!(!probe.reads().contains(&Read::Written(file(PARENT))));
    let probe = probe.failing(Read::Subjectsets(file(PARENT)), down());
    let asked = members(&folder("specs", OWNER));
    assert!(is_member(&probe.check(&file(VIEWER), &asked)));

    let history = written(
        flat_rules(&via(PARENT, Q))?,
        &[
            (file(PARENT), named(FOLDER, "specs")),
            (folder("specs", Q), named(FOLDER, "specs")),
            (specs, alice()),
        ],
    );
    let probe = Probe::new(&history).failing(Read::Subjects(file(PARENT)), down());
    assert_eq!(probe.check(&file(VIEWER), &alice()), RETRY);
    assert!(is_member(
        &probe.check(&file(VIEWER), &named(FOLDER, "specs"))
    ));
    Ok(())
}

#[test]
fn a_list_of_every_subject_is_not_read_again_for_this() -> TestResult {
    let viewer = union([via(PARENT, Q), computed(PARENT)]);
    let history = written(flat_rules(&viewer)?, &[(file(PARENT), alice())]);
    let probe = Probe::new(&history);
    for (asked, expected) in [(alice(), true), (bob(), false)] {
        assert_eq!(is_member(&probe.check(&file(VIEWER), &asked)), expected);
        assert_eq!(
            probe.reads(),
            [
                Read::Relation(id(FILE, VIEWER)),
                Read::Relation(id(FILE, PARENT)),
                Read::Subjects(file(PARENT)),
            ]
        );
    }
    Ok(())
}

#[test]
fn a_list_read_once_serves_every_operand() -> TestResult {
    let viewer = union([
        this(),
        this(),
        via(PARENT, Q),
        via(PARENT, Q),
        computed(EDITOR),
    ]);
    let history = written(
        flat_rules(&viewer)?,
        &[(file(PARENT), named(FOLDER, "specs"))],
    );
    let probe = Probe::new(&history);
    assert_eq!(probe.check(&file(VIEWER), &alice()), NOT_MEMBER);
    let reads = probe.reads();
    assert_eq!(reads.len(), reads.iter().collect::<HashSet<_>>().len());
    Ok(())
}

#[test]
fn met_through_two_excluded_sides_a_set_still_hangs_on_the_loop() -> TestResult {
    let history = declare(
        History::default(),
        1,
        id(FILE, VIEWER),
        &excl(this(), computed(BANNED)),
    )?;
    let history = declare(
        history,
        1,
        id(FILE, BANNED),
        &excl(this(), computed(VIEWER)),
    )?;
    let history = written(history, &[(file(VIEWER), alice()), (file(BANNED), alice())]);
    let probe = Probe::new(&history);
    assert_eq!(probe.check(&file(VIEWER), &alice()), CONTRADICTORY);
    assert_eq!(probe.check(&file(BANNED), &alice()), CONTRADICTORY);
    Ok(())
}

#[test]
fn a_loop_that_needs_both_sides_of_an_intersection_holds_nobody() -> TestResult {
    let viewer = inter([excl(this(), computed(BANNED)), computed(OWNER)]);
    let history = declare(History::default(), 1, id(FILE, VIEWER), &viewer)?;
    let history = declare(history, 1, id(FILE, BANNED), &computed(VIEWER))?;
    let history = declare(history, 1, id(FILE, OWNER), &computed(VIEWER))?;
    let history = written(history, &[(file(VIEWER), alice())]);
    assert_eq!(
        Probe::new(&history).check(&file(VIEWER), &alice()),
        NOT_MEMBER
    );
    Ok(())
}

#[test]
fn a_member_reached_inside_a_loop_cites_every_fact_it_rests_on() -> TestResult {
    let viewer = union([inter([this(), computed(EDITOR)]), computed(OWNER)]);
    let history = written(
        flat_rules(&viewer)?,
        &[
            (file(VIEWER), members(&team("a"))),
            (team("a"), members(&team("b"))),
            (team("b"), members(&team("a"))),
            (team("b"), members(&team("c"))),
            (team("c"), alice()),
            (file(EDITOR), alice()),
        ],
    );
    assert_eq!(
        grounds(Probe::new(&history).check(&file(VIEWER), &alice())),
        exactly([
            fact(&file(VIEWER), members(&team("a"))),
            fact(&team("a"), members(&team("b"))),
            fact(&team("b"), members(&team("c"))),
            fact(&team("c"), alice()),
            fact(&file(EDITOR), alice()),
        ])
    );
    Ok(())
}

#[test]
fn a_set_solved_after_its_walk_cites_the_fact_it_was_reached_by() -> TestResult {
    let viewer = inter([computed(A), computed(B)]);
    let either = union([this(), computed(OWNER)]);
    let history = declare(flat_rules(&viewer)?, 1, id(FILE, A), &either)?;
    let history = written(
        history,
        &[
            (file(A), members(&file(B))),
            (file(B), members(&file(A))),
            (file(OWNER), alice()),
        ],
    );
    assert_eq!(
        grounds(Probe::new(&history).check(&file(VIEWER), &alice())),
        exactly([
            fact(&file(B), members(&file(A))),
            fact(&file(OWNER), alice()),
        ])
    );
    Ok(())
}

fn design(relation: NameId) -> Subjectset {
    set(FILE, "design", relation)
}

fn docs() -> Result<History, ReadError> {
    let viewer = excl(
        union([this(), computed(EDITOR), via(PARENT, VIEWER)]),
        computed(BANNED),
    );
    let editor = union([this(), computed(OWNER)]);
    let auditor = inter([this(), computed(VIEWER)]);
    let mut history = document_rules()?;
    for namespace in [FILE, FOLDER] {
        for (name, rewrite) in [(VIEWER, &viewer), (EDITOR, &editor), (AUDITOR, &auditor)] {
            history = declare(history, 1, id(namespace, name), rewrite)?;
        }
    }
    Ok(written(
        history,
        &[
            (design(PARENT), named(FOLDER, "specs")),
            (folder("specs", PARENT), named(FOLDER, "root")),
            (folder("root", VIEWER), members(&team("eng"))),
            (folder("root", VIEWER), identity("erin")),
            (folder("specs", BANNED), identity("erin")),
            (team("eng"), alice()),
            (design(OWNER), identity("carol")),
            (folder("specs", VIEWER), bob()),
            (design(BANNED), bob()),
            (design(AUDITOR), alice()),
            (design(AUDITOR), identity("dave")),
            (design(AUDITOR), identity("erin")),
        ],
    ))
}

#[test]
fn the_documents_of_a_folder_tree() -> TestResult {
    let probe = Probe::new(&docs()?);
    for (set, who, member) in [
        (design(EDITOR), "carol", true),
        (design(VIEWER), "carol", true),
        (folder("root", VIEWER), "alice", true),
        (folder("specs", VIEWER), "alice", true),
        (design(VIEWER), "alice", true),
        (folder("specs", VIEWER), "bob", true),
        (design(VIEWER), "bob", false),
        (folder("root", VIEWER), "erin", true),
        (folder("specs", VIEWER), "erin", false),
        (design(VIEWER), "erin", false),
        (design(AUDITOR), "alice", true),
        (design(AUDITOR), "dave", false),
        (design(AUDITOR), "erin", false),
        (design(VIEWER), "mallory", false),
        (set(FILE, "nowhere", VIEWER), "alice", false),
    ] {
        assert_eq!(is_member(&probe.check(&set, &identity(who))), member);
    }
    Ok(())
}

#[test]
fn grounds_cite_the_facts_along_the_path() -> TestResult {
    let probe = Probe::new(&docs()?);
    let path = [
        fact(&design(PARENT), named(FOLDER, "specs")),
        fact(&folder("specs", PARENT), named(FOLDER, "root")),
        fact(&folder("root", VIEWER), members(&team("eng"))),
        fact(&team("eng"), alice()),
    ];
    assert_eq!(
        grounds(probe.check(&design(VIEWER), &alice())),
        exactly(path.clone())
    );
    assert_eq!(
        grounds(probe.check(&design(VIEWER), &identity("carol"))),
        exactly([fact(&design(OWNER), identity("carol"))])
    );
    let audited = iter::once(fact(&design(AUDITOR), alice())).chain(path);
    assert_eq!(
        grounds(probe.check(&design(AUDITOR), &alice())),
        exactly(audited)
    );
    Ok(())
}

#[test]
fn each_ground_is_cited_once() -> TestResult {
    let viewer = inter([computed(OWNER), computed(OWNER), this(), this()]);
    let history = written(
        flat_rules(&viewer)?,
        &[(file(OWNER), alice()), (file(VIEWER), alice())],
    );
    let outcome = Probe::new(&history).check(&file(VIEWER), &alice());
    assert!(matches!(outcome, Ok(Verdict::Member(grounds)) if grounds.len() == 2));
    Ok(())
}

fn on_a_small_stack<T: Send>(test: impl FnOnce() -> T + Send) -> Option<T> {
    thread::scope(|scope| {
        let small = thread::Builder::new().stack_size(256 * 1024);
        let running = small.spawn_scoped(scope, test).ok()?;
        running.join().ok()
    })
}

const DEEP: u32 = 100_000;
const DEPTH: usize = DEEP as usize;

fn nested(open: &[u32], innermost: &[u32], close: &[u32]) -> Result<Bytecode, ReadError> {
    let words: Vec<u32> = iter::repeat_n(open, DEPTH)
        .flatten()
        .chain(innermost)
        .chain(iter::repeat_n(close, DEPTH).flatten())
        .copied()
        .collect();
    Bytecode::new(words)
}

#[test]
fn rewrites_nested_very_deeply() -> TestResult {
    let this = [1];
    let banned = [2, BANNED.0];
    let viewer = [2, VIEWER.0];
    let shapes = [
        (nested(&[4, 2], &this, &this)?, [true, false]),
        (nested(&[5, 2], &this, &this)?, [true, false]),
        (nested(&[6], &this, &banned)?, [true, false]),
        (nested(&[4, 2, 1], &this, &[])?, [true, false]),
        (nested(&[4, 2], &viewer, &viewer)?, [false, false]),
        (nested(&[4, 2], &viewer, &this)?, [true, false]),
        (nested(&[6], &viewer, &banned)?, [false, false]),
    ];
    for (code, expected) in shapes {
        let history = History::default()
            .declare(Revision(1), id(FILE, VIEWER), code)
            .declare(Revision(1), id(FILE, BANNED), Bytecode::new([1])?)
            .write(Revision(2), &file(VIEWER), &alice());
        let found = on_a_small_stack(|| {
            let probe = Probe::new(&history);
            [alice(), bob()].map(|who| is_member(&probe.check(&file(VIEWER), &who)))
        });
        assert_eq!(found, Some(expected));
    }
    Ok(())
}

fn link(at: usize) -> Subjectset {
    team(&at.to_string())
}

fn long_chain() -> Result<History, ReadError> {
    let history = team_rules(1)?;
    let history = (0..DEPTH).fold(history, |history, at| {
        history.write(Revision(2), &link(at), &members(&link(at + 1)))
    });
    Ok(history.write(Revision(2), &link(DEPTH), &alice()))
}

#[test]
fn a_long_chain_of_facts_with_a_high_limit() -> TestResult {
    let chain = long_chain()?;
    let ringed = chain
        .clone()
        .write(Revision(2), &link(DEPTH), &members(&link(0)));
    for history in [chain, ringed] {
        let found = on_a_small_stack(|| {
            let probe = Probe::new(&history);
            (
                grounds(probe.check_within(&link(0), &alice(), DEEP)).len(),
                probe.check_within(&link(0), &bob(), DEEP),
                probe.check(&link(0), &alice()),
            )
        });
        assert_eq!(found, Some((DEPTH + 1, NOT_MEMBER, LIMIT)));
    }
    Ok(())
}

#[test]
fn a_loop_solved_from_its_far_end() -> TestResult {
    let history = long_chain()?.retire(Revision(3), &link(DEPTH), &alice());
    let history = (1..=DEPTH).fold(history, |history, at| {
        history.write(Revision(2), &link(at), &members(&link(at - 1)))
    });
    let history = history
        .write(Revision(2), &link(0), &members(&link(DEPTH + 1)))
        .write(Revision(2), &link(DEPTH + 1), &alice());
    let probe = Probe::new(&history);
    assert!(is_member(&probe.check_within(&link(0), &alice(), DEEP)));
    Ok(())
}

#[test]
fn eighty_groups_that_all_contain_each_other() -> TestResult {
    let mut history = team_rules(1)?;
    for group in 0..80 {
        for other in (0..80).filter(|other| *other != group) {
            history = history.write(Revision(2), &link(group), &members(&link(other)));
        }
    }
    let probe = Probe::new(&history);
    assert_eq!(probe.check(&link(0), &alice()), NOT_MEMBER);
    assert_eq!(probe.reads().len(), 1 + 80 * 2);
    Ok(())
}

#[test]
fn thirty_levels_of_two_groups_each() -> TestResult {
    let group = |level: usize, side: usize| team(&format!("{level}-{side}"));
    let mut history = team_rules(1)?;
    for level in 0..29 {
        for (side, other) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
            let below = members(&group(level + 1, other));
            history = history.write(Revision(2), &group(level, side), &below);
        }
    }
    let probe = Probe::new(&history);
    assert_eq!(probe.check(&group(0, 0), &alice()), NOT_MEMBER);
    assert_eq!(probe.reads().len(), 1 + 59 * 2);
    Ok(())
}

const NAMES: [NameId; 3] = [VIEWER, EDITOR, OWNER];
const SPACES: [NamespaceId; 2] = [FILE, TEAM];
const RESOURCES: [&str; 2] = ["x", "y"];

fn every_relation() -> Vec<RelationId> {
    SPACES
        .iter()
        .flat_map(|space| NAMES.map(|name| id(*space, name)))
        .collect()
}

fn every_resource() -> Vec<Resource> {
    SPACES
        .iter()
        .flat_map(|space| RESOURCES.map(|name| resource(*space, name)))
        .collect()
}

fn every_set() -> Vec<Subjectset> {
    every_resource()
        .into_iter()
        .flat_map(|resource| {
            NAMES.map(|relation| Subjectset {
                resource: resource.clone(),
                relation,
            })
        })
        .collect()
}

fn any_subject() -> impl Strategy<Value = Subject> {
    prop_oneof![
        5 => Just(alice()),
        4 => select(every_set()).prop_map(Subject::Subjectset),
        1 => select(every_resource()).prop_map(Subject::ResourceMember),
    ]
}

fn any_question() -> impl Strategy<Value = (Subjectset, Subject)> {
    let subject = prop_oneof![
        4 => Just(alice()),
        1 => any_subject(),
    ];
    (select(every_set()), subject)
}

fn any_rewrite() -> impl Strategy<Value = Expr> {
    let name = || select(NAMES.to_vec());
    let leaf = prop_oneof![
        5 => Just(this()),
        2 => name().prop_map(computed),
        1 => (name(), name()).prop_map(|(factset, to)| via(factset, to)),
    ];
    leaf.prop_recursive(3, 12, 3, |inner| {
        prop_oneof![
            collection::vec(inner.clone(), 1..4).prop_map(union),
            collection::vec(inner.clone(), 1..4).prop_map(inter),
            (inner.clone(), inner).prop_map(|(base, excluded)| excl(base, excluded)),
        ]
    })
}

#[derive(Clone, Debug)]
struct Story {
    first: Vec<Option<Expr>>,
    later: Vec<(u64, RelationId, Option<Expr>)>,
    facts: Vec<(u64, Subjectset, Subject)>,
    retired: Vec<(u64, Index)>,
}

fn any_story() -> impl Strategy<Value = Story> {
    let first = collection::vec(option::weighted(0.9, any_rewrite()), every_relation().len());
    let later = collection::vec(
        (
            2..6_u64,
            select(every_relation()),
            option::of(any_rewrite()),
        ),
        0..4,
    );
    let facts = collection::vec((1..6_u64, select(every_set()), any_subject()), 8..48);
    let retired = collection::vec((2..6_u64, any::<Index>()), 0..6);
    (first, later, facts, retired).prop_map(|(first, later, facts, retired)| Story {
        first,
        later,
        facts,
        retired,
    })
}

struct Told {
    history: History,
    rewrites: HashMap<Bytecode, Expr>,
}

fn tell(story: &Story) -> Result<Told, ReadError> {
    let first = every_relation()
        .into_iter()
        .zip(&story.first)
        .filter_map(|(id, rewrite)| rewrite.clone().map(|rewrite| (1, id, Some(rewrite))));
    let mut history = History::default();
    let mut rewrites = HashMap::new();
    for (at, id, rewrite) in first.chain(story.later.clone()) {
        history = match rewrite {
            Some(rewrite) => {
                let code = Bytecode::new(rewrite.words())?;
                rewrites.insert(code.clone(), rewrite);
                history.declare(Revision(at), id, code)
            }
            None => history.retire_relation(Revision(at), id),
        };
    }
    for (at, set, subject) in &story.facts {
        history = history.write(Revision(*at), set, subject);
    }
    for (at, which) in &story.retired {
        if !story.facts.is_empty()
            && let Some((_, set, subject)) = story.facts.get(which.index(story.facts.len()))
        {
            history = history.retire(Revision(*at), set, subject);
        }
    }
    Ok(Told { history, rewrites })
}

#[derive(Clone, Default)]
struct Known {
    rules: HashMap<RelationId, Option<(Revision, Expr)>>,
    looked_up: HashMap<Subjectset, Option<Revision>>,
    subjectsets: HashMap<Subjectset, Vec<(Subjectset, Revision)>>,
    subjects: HashMap<Subjectset, Vec<(Subject, Revision)>>,
}

fn revision_in<T: PartialEq>(list: &[(T, Revision)], wanted: &T) -> Option<Revision> {
    list.iter()
        .find(|(listed, _)| listed == wanted)
        .map(|(_, written)| *written)
}

impl Known {
    fn from(told: &Told, asked: &Subject, reads: &[Read]) -> Result<Self, ReadError> {
        let store = MemoryReader::new(&told.history, Revision(LATEST));
        let mut known = Self::default();
        for read in reads {
            match read {
                Read::Relation(id) => {
                    let rule = block_on(store.relation(*id))?.and_then(|relation| {
                        let rewrite = told.rewrites.get(&relation.rewrite)?;
                        Some((relation.epoch, rewrite.clone()))
                    });
                    known.rules.insert(*id, rule);
                }
                Read::Written(set) => {
                    let found = block_on(store.written(set, asked))?;
                    known.looked_up.insert(set.clone(), found);
                }
                Read::Subjectsets(set) => {
                    let found = block_on(store.subjectsets(set))?;
                    known.subjectsets.insert(set.clone(), found);
                }
                Read::Subjects(set) => {
                    let found = block_on(store.subjects(set))?;
                    known.subjects.insert(set.clone(), found);
                }
            }
        }
        Ok(known)
    }

    fn truth(told: &Told, asked: &Subject) -> Result<Self, ReadError> {
        let relations = every_relation().into_iter().map(Read::Relation);
        let facts = every_set().into_iter().map(Read::Subjects);
        let reads: Vec<_> = relations.chain(facts).collect();
        Self::from(told, asked, &reads)
    }

    fn direct(&self, set: &Subjectset, asked: &Subject) -> Option<Option<Revision>> {
        let listed = self.subjects.get(set).map(|all| revision_in(all, asked));
        let nested = match asked {
            Subject::Subjectset(asked) => self
                .subjectsets
                .get(set)
                .map(|sets| revision_in(sets, asked)),
            _ => None,
        };
        self.looked_up.get(set).copied().or(listed).or(nested)
    }

    fn under(&self, set: &Subjectset, asked: &Subject) -> (Vec<(Subject, Revision)>, bool) {
        if let Some(all) = self.subjects.get(set) {
            return (all.clone(), false);
        }
        let sets = self.subjectsets.get(set).into_iter().flatten();
        let mut known: Vec<_> = sets
            .map(|(set, written)| (members(set), *written))
            .collect();
        if let Some(Some(written)) = self.looked_up.get(set) {
            known.push((asked.clone(), *written));
        }
        (known, true)
    }

    fn nested(&self, set: &Subjectset) -> Option<Vec<(Subjectset, Revision)>> {
        let listed = self.subjects.get(set).map(|all| {
            all.iter()
                .filter_map(|(subject, written)| match subject {
                    Subject::Subjectset(set) => Some((set.clone(), *written)),
                    _ => None,
                })
                .collect()
        });
        self.subjectsets.get(set).cloned().or(listed)
    }

    fn counts(&self, set: &Subjectset, subject: &Subject, written: Revision, upper: bool) -> bool {
        let of_subject = match subject {
            Subject::Subjectset(set) => Some(set),
            _ => None,
        };
        let passes = iter::once(set).chain(of_subject).map(|set| {
            self.rules
                .get(&relation_of(set))
                .map(|rule| rule.as_ref().is_some_and(|(epoch, _)| *epoch <= written))
        });
        let passes: Vec<_> = passes.collect();
        if upper {
            passes.iter().all(|passes| *passes != Some(false))
        } else {
            passes.iter().all(|passes| *passes == Some(true))
        }
    }
}

type Side = (Subjectset, Vec<usize>);

#[derive(Clone, PartialEq, Default)]
struct Bound {
    sets: HashSet<Subjectset>,
    excluded: HashSet<Side>,
}

struct Reference<'a> {
    known: &'a Known,
    asked: &'a Subject,
}

fn excluded_sides<'a>(
    rewrite: &'a Expr,
    path: Vec<usize>,
    found: &mut Vec<(Vec<usize>, &'a Expr)>,
) {
    let children: Vec<&Expr> = match rewrite {
        Expr::Union(operands) | Expr::Intersection(operands) => operands.iter().collect(),
        Expr::Exclusion(base, excluded) => {
            let mut side = path.clone();
            side.push(1);
            found.push((side, excluded));
            vec![base, excluded]
        }
        _ => Vec::new(),
    };
    for (at, child) in children.into_iter().enumerate() {
        let mut path = path.clone();
        path.push(at);
        excluded_sides(child, path, found);
    }
}

impl Reference<'_> {
    fn holds(
        &self,
        set: &Subjectset,
        rewrite: &Expr,
        path: &[usize],
        now: &Bound,
        guess: &HashSet<Side>,
        upper: bool,
    ) -> bool {
        let child = |at: usize, rewrite: &Expr| {
            let path: Vec<_> = path.iter().copied().chain([at]).collect();
            self.holds(set, rewrite, &path, now, guess, upper)
        };
        let beside = |relation: NameId| Subjectset {
            resource: set.resource.clone(),
            relation,
        };
        match rewrite {
            Expr::This => {
                let direct = match self.known.direct(set, self.asked) {
                    None => upper,
                    Some(found) => found
                        .is_some_and(|written| self.known.counts(set, self.asked, written, upper)),
                };
                direct
                    || match self.known.nested(set) {
                        None => upper,
                        Some(sets) => sets.iter().any(|(to, written)| {
                            let subject = members(to);
                            self.known.counts(set, &subject, *written, upper)
                                && now.sets.contains(to)
                        }),
                    }
            }
            Expr::Computed(relation) => now.sets.contains(&beside(*relation)),
            Expr::FactTo { factset, name } => {
                let under = beside(*factset);
                if matches!(self.known.rules.get(&relation_of(&under)), Some(None)) {
                    return false;
                }
                let (all, unread) = self.known.under(&under, self.asked);
                (unread && upper)
                    || all.iter().any(|(subject, written)| {
                        let named = match subject {
                            Subject::Subjectset(set) => Some(&set.resource),
                            Subject::ResourceMember(resource) => Some(resource),
                            Subject::Identity(_) => None,
                        };
                        named.is_some_and(|resource| {
                            let to = Subjectset {
                                resource: resource.clone(),
                                relation: *name,
                            };
                            self.known.counts(&under, subject, *written, upper)
                                && now.sets.contains(&to)
                        })
                    })
            }
            Expr::Union(operands) => operands.iter().enumerate().any(|(at, e)| child(at, e)),
            Expr::Intersection(operands) => operands.iter().enumerate().all(|(at, e)| child(at, e)),
            Expr::Exclusion(base, _) => {
                let side: Vec<_> = path.iter().copied().chain([1]).collect();
                child(0, base) && !guess.contains(&(set.clone(), side))
            }
        }
    }

    fn smallest(&self, guess: &HashSet<Side>, upper: bool) -> Bound {
        let mut now = Bound::default();
        loop {
            let mut next = now.clone();
            for set in every_set() {
                let rewrite = match self.known.rules.get(&relation_of(&set)) {
                    None => {
                        if upper {
                            next.sets.insert(set);
                        }
                        continue;
                    }
                    Some(None) => continue,
                    Some(Some((_, rewrite))) => rewrite,
                };
                if self.holds(&set, rewrite, &[], &now, guess, upper) {
                    next.sets.insert(set.clone());
                }
                let mut sides = Vec::new();
                excluded_sides(rewrite, Vec::new(), &mut sides);
                for (path, side) in sides {
                    if self.holds(&set, side, &path, &now, guess, upper) {
                        next.excluded.insert((set.clone(), path));
                    }
                }
            }
            if next == now {
                return now;
            }
            now = next;
        }
    }

    fn bounds(&self) -> (Bound, Bound) {
        let mut lower = Bound::default();
        loop {
            let upper = self.smallest(&lower.excluded, true);
            let next = self.smallest(&upper.excluded, false);
            if next == lower {
                return (lower, upper);
            }
            lower = next;
        }
    }
}

fn grounds_suffice(
    known: &Known,
    set: &Subjectset,
    asked: &Subject,
    grounds: &[Fact],
) -> Result<(), TestCaseError> {
    let mut alone = Known {
        rules: known.rules.clone(),
        subjects: every_set()
            .into_iter()
            .map(|set| (set, Vec::new()))
            .collect(),
        ..Known::default()
    };
    for ground in grounds {
        let (returned, _) = known.under(&ground.set, asked);
        let written = revision_in(&returned, &ground.subject);
        prop_assert!(written.is_some(), "no read returned {ground:?}");
        let Some(written) = written else { continue };
        prop_assert!(
            known.counts(&ground.set, &ground.subject, written, false),
            "{ground:?} doesn't count"
        );
        alone
            .subjects
            .entry(ground.set.clone())
            .or_default()
            .push((ground.subject.clone(), written));
    }
    let (_, upper) = Reference { known, asked }.bounds();
    let cited = Reference {
        known: &alone,
        asked,
    };
    let reached = cited.smallest(&upper.excluded, false);
    prop_assert!(reached.sets.contains(set), "{grounds:?} don't suffice");
    Ok(())
}

fn any_read() -> impl Strategy<Value = Read> {
    prop_oneof![
        select(every_relation()).prop_map(Read::Relation),
        select(every_set()).prop_map(Read::Written),
        select(every_set()).prop_map(Read::Subjectsets),
        select(every_set()).prop_map(Read::Subjects),
    ]
}

fn any_error() -> impl Strategy<Value = ReadError> {
    select(vec![down(), ReadError::BadData("cut short".into())])
}

fn agrees(
    story: &Story,
    failures: &[(Read, ReadError)],
    set: &Subjectset,
    asked: &Subject,
    limit: u32,
) -> Result<(), TestCaseError> {
    let told = tell(story)?;
    let probe = failures
        .iter()
        .fold(Probe::new(&told.history), |probe, (read, error)| {
            probe.failing(read.clone(), error.clone())
        });
    let outcome = probe.check_within(set, asked, limit);
    let reads = probe.reads();
    let once: HashSet<_> = reads.iter().collect();
    prop_assert_eq!(once.len(), reads.len(), "a read was repeated: {:?}", reads);

    let returned: Vec<_> = reads
        .iter()
        .filter(|read| !probe.failures.contains_key(read))
        .cloned()
        .collect();
    let known = Known::from(&told, asked, &returned)?;
    let (lower, upper) = Reference {
        known: &known,
        asked,
    }
    .bounds();
    let truth = Known::truth(&told, asked)?;
    let (member, possible) = Reference {
        known: &truth,
        asked,
    }
    .bounds();
    let met = |failed: bool| {
        reads.iter().any(|read| {
            matches!(probe.failures.get(read), Some(ReadError::Failed(_)) if failed)
                || matches!(probe.failures.get(read), Some(ReadError::BadData(_)) if !failed)
        })
    };
    match outcome {
        Ok(Verdict::Member(grounds)) => {
            prop_assert!(lower.sets.contains(set), "the reads don't give member");
            prop_assert!(member.sets.contains(set), "not a member");
            grounds_suffice(&known, set, asked, &grounds)?;
        }
        Ok(Verdict::NotMember) => {
            prop_assert!(!upper.sets.contains(set), "the reads don't give not member");
            prop_assert!(!possible.sets.contains(set), "not out");
        }
        Err(error) => {
            prop_assert_eq!(error.failed_read, met(true));
            prop_assert_eq!(error.bad_data, met(false));
            prop_assert_eq!(error.retry(), met(true));
            if !error.limit_passed {
                let undecided = !lower.sets.contains(set) && upper.sets.contains(set);
                prop_assert!(undecided, "the reads decide, and there is no verdict");
            }
        }
    }
    Ok(())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(3000))]

    #[test]
    fn verdicts_are_those_of_the_bounds(
        story in any_story(),
        (set, asked) in any_question(),
    ) {
        agrees(&story, &[], &set, &asked, 1000)?;
    }

    #[test]
    fn failed_reads_and_bad_data_never_change_a_verdict(
        story in any_story(),
        failures in collection::vec((any_read(), any_error()), 1..10),
        (set, asked) in any_question(),
    ) {
        agrees(&story, &failures, &set, &asked, 1000)?;
    }

    #[test]
    fn a_limit_gives_an_error_and_never_another_verdict(
        story in any_story(),
        (set, asked) in any_question(),
        limit in 0..4_u32,
    ) {
        agrees(&story, &[], &set, &asked, limit)?;
    }
}
