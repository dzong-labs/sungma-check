//! The edge cases of the `RelationReader` and `FactReader` documents, on the
//! in-memory reader.

use std::{
    pin::pin,
    task::{Context, Poll, Waker},
};

use proptest::{collection, prelude::*, sample::select};
use sungma_check::{
    Bytecode, FactReader, Identity, NameId, NamespaceId, ReadError, Relation, RelationId,
    RelationReader, Resource, ResourceId, Revision, Subject, Subjectset,
    testkit::{History, MemoryReader},
};

type TestResult = Result<(), ReadError>;

const FILE: NamespaceId = NamespaceId(1);
const TEAM: NamespaceId = NamespaceId(2);

const VIEWER: NameId = NameId(1);
const EDITOR: NameId = NameId(2);
const OWNER: NameId = NameId(3);
const BANNED: NameId = NameId(4);
const MEMBER: NameId = NameId(5);
const PARENT: NameId = NameId(6);

const THIS: &[u32] = &[1];

/// The in-memory reader never waits, so polling until ready is enough.
fn block_on<T>(future: impl Future<Output = T>) -> T {
    let mut future = pin!(future);
    let mut context = Context::from_waker(Waker::noop());
    loop {
        if let Poll::Ready(output) = future.as_mut().poll(&mut context) {
            return output;
        }
    }
}

fn id(namespace: NamespaceId, name: NameId) -> RelationId {
    RelationId { namespace, name }
}

fn resource(namespace: NamespaceId, id: &str) -> Resource {
    Resource {
        namespace,
        id: ResourceId::new(id),
    }
}

fn set(namespace: NamespaceId, id: &str, relation: NameId) -> Subjectset {
    Subjectset {
        resource: resource(namespace, id),
        relation,
    }
}

fn identity(name: &str) -> Subject {
    Subject::Identity(Identity::new(name))
}

fn code(words: &[u32]) -> Result<Bytecode, ReadError> {
    Bytecode::new(words)
}

fn at(history: &History, revision: u64) -> MemoryReader {
    MemoryReader::new(history, Revision(revision))
}

fn relation(reader: &MemoryReader, id: RelationId) -> Result<Option<Relation>, ReadError> {
    block_on(reader.relation(id))
}

fn epoch(reader: &MemoryReader, id: RelationId) -> Result<Option<Revision>, ReadError> {
    Ok(relation(reader, id)?.map(|relation| relation.epoch))
}

fn rewrite(reader: &MemoryReader, id: RelationId) -> Result<Option<Bytecode>, ReadError> {
    Ok(relation(reader, id)?.map(|relation| relation.rewrite))
}

fn subjects(
    reader: &MemoryReader,
    set: &Subjectset,
) -> Result<Vec<(Subject, Revision)>, ReadError> {
    block_on(reader.subjects(set))
}

fn subjectsets(
    reader: &MemoryReader,
    set: &Subjectset,
) -> Result<Vec<(Subjectset, Revision)>, ReadError> {
    block_on(reader.subjectsets(set))
}

fn written(
    reader: &MemoryReader,
    set: &Subjectset,
    subject: &Subject,
) -> Result<Option<Revision>, ReadError> {
    block_on(reader.written(set, subject))
}

#[test]
fn rre1_never_introduced_retired_or_no_namespace() -> TestResult {
    let history = History::default()
        .declare(Revision(10), id(FILE, VIEWER), code(THIS)?)
        .retire_relation(Revision(20), id(FILE, VIEWER));
    let reader = at(&history, 25);
    assert_eq!(relation(&reader, id(FILE, EDITOR))?, None);
    assert_eq!(relation(&reader, id(FILE, VIEWER))?, None);
    assert_eq!(relation(&reader, id(NamespaceId(9), VIEWER))?, None);
    Ok(())
}

#[test]
fn rre2_before_it_was_introduced() -> TestResult {
    let viewer = id(FILE, VIEWER);
    let history = History::default().declare(Revision(10), viewer, code(THIS)?);
    assert_eq!(relation(&at(&history, 9), viewer)?, None);
    assert_eq!(
        relation(&at(&history, 10), viewer)?,
        Some(Relation {
            id: viewer,
            epoch: Revision(10),
            rewrite: code(THIS)?,
        })
    );
    Ok(())
}

#[test]
fn rre3_retired_then_another_of_the_same_name() -> TestResult {
    let viewer = id(FILE, VIEWER);
    let history = History::default()
        .declare(Revision(10), viewer, code(THIS)?)
        .retire_relation(Revision(20), viewer)
        .declare(Revision(30), viewer, code(THIS)?);
    assert_eq!(epoch(&at(&history, 15), viewer)?, Some(Revision(10)));
    assert_eq!(epoch(&at(&history, 25), viewer)?, None);
    assert_eq!(epoch(&at(&history, 35), viewer)?, Some(Revision(30)));
    Ok(())
}

#[test]
fn rre4_a_new_rewrite_for_the_same_relation() -> TestResult {
    let viewer = id(FILE, VIEWER);
    let this_or_owner = code(&[4, 2, 1, 2, OWNER.0])?;
    let history = History::default()
        .declare(Revision(10), viewer, code(THIS)?)
        .declare(Revision(20), viewer, this_or_owner.clone());
    let reader = at(&history, 25);
    assert_eq!(rewrite(&reader, viewer)?, Some(this_or_owner));
    assert_eq!(epoch(&reader, viewer)?, Some(Revision(10)));
    Ok(())
}

#[test]
fn rre5_two_relations_of_one_namespace_read_apart() -> TestResult {
    let viewer = id(FILE, VIEWER);
    let editor = id(FILE, EDITOR);
    let computed_viewer = code(&[2, VIEWER.0])?;
    let computed_editor = code(&[2, EDITOR.0])?;
    let history = History::default()
        .declare(Revision(10), viewer, code(THIS)?)
        .declare(Revision(10), editor, computed_viewer.clone())
        .declare(Revision(20), viewer, computed_editor.clone())
        .declare(Revision(20), editor, code(THIS)?);

    let before = at(&history, 19);
    assert_eq!(rewrite(&before, viewer)?, Some(code(THIS)?));
    assert_eq!(rewrite(&before, editor)?, Some(computed_viewer));

    let after = at(&history, 20);
    assert_eq!(rewrite(&after, viewer)?, Some(computed_editor));
    assert_eq!(rewrite(&after, editor)?, Some(code(THIS)?));
    Ok(())
}

#[test]
fn rre6_a_fact_seen_and_its_relation_with_it() -> TestResult {
    let member = id(TEAM, MEMBER);
    let team = set(TEAM, "eng", MEMBER);
    let alice = identity("alice");
    let history = History::default()
        .write(Revision(7), &team, &alice)
        .declare(Revision(5), member, code(THIS)?);
    let reader = at(&history, 7);
    assert_eq!(written(&reader, &team, &alice)?, Some(Revision(7)));
    assert_eq!(epoch(&reader, member)?, Some(Revision(5)));
    Ok(())
}

#[test]
fn rre7_a_store_that_is_down() -> TestResult {
    let viewer = id(FILE, VIEWER);
    let down = ReadError::Failed("down".into());
    let history = History::default().declare(Revision(10), viewer, code(THIS)?);
    let reader = at(&history, 10)
        .fail_relation(viewer, down.clone())
        .fail_relation(id(FILE, BANNED), down.clone());
    assert_eq!(relation(&reader, viewer), Err(down.clone()));
    assert_eq!(relation(&reader, id(FILE, BANNED)), Err(down));
    Ok(())
}

#[test]
fn rre10_a_rewrite_that_names_a_relation_that_is_not_live() -> TestResult {
    let viewer = id(FILE, VIEWER);
    let through_parent = code(&[3, PARENT.0, VIEWER.0])?;
    let history = History::default().declare(Revision(10), viewer, through_parent.clone());
    let reader = at(&history, 10);
    assert_eq!(relation(&reader, id(TEAM, VIEWER))?, None);
    assert_eq!(rewrite(&reader, viewer)?, Some(through_parent));
    Ok(())
}

#[test]
fn fre1_the_ends_of_a_span() -> TestResult {
    let viewers = set(FILE, "x", VIEWER);
    let bob = identity("bob");
    let history = History::default()
        .write(Revision(10), &viewers, &bob)
        .retire(Revision(20), &viewers, &bob);
    for (revision, stored) in [(9, false), (10, true), (19, true), (20, false)] {
        let expected = stored.then_some(Revision(10));
        assert_eq!(written(&at(&history, revision), &viewers, &bob)?, expected);
    }

    let at_once = History::default()
        .retire(Revision(10), &viewers, &bob)
        .write(Revision(10), &viewers, &bob);
    assert_eq!(subjects(&at(&at_once, 10), &viewers)?, []);
    Ok(())
}

#[test]
fn fre2_retired_and_written_again() -> TestResult {
    let viewers = set(FILE, "x", VIEWER);
    let bob = identity("bob");
    let history = History::default()
        .write(Revision(10), &viewers, &bob)
        .retire(Revision(20), &viewers, &bob)
        .write(Revision(30), &viewers, &bob);
    let reader = at(&history, 35);
    assert_eq!(subjects(&reader, &viewers)?, [(bob.clone(), Revision(30))]);
    assert_eq!(written(&reader, &viewers, &bob)?, Some(Revision(30)));
    Ok(())
}

/// `file:x#viewer@team:eng#member` written at 12, and `member` retired at 20
/// (FRE3, FRE4).
fn orphaned() -> Result<(History, Subjectset, Subjectset), ReadError> {
    let viewers = set(FILE, "x", VIEWER);
    let team = set(TEAM, "eng", MEMBER);
    let history = History::default()
        .declare(Revision(5), id(TEAM, MEMBER), code(THIS)?)
        .write(Revision(12), &viewers, &Subject::Subjectset(team.clone()))
        .retire_relation(Revision(20), id(TEAM, MEMBER));
    Ok((history, viewers, team))
}

#[test]
fn fre3_an_orphaned_fact() -> TestResult {
    let (history, viewers, team) = orphaned()?;
    let reader = at(&history, 25);
    assert_eq!(relation(&reader, id(TEAM, MEMBER))?, None);
    assert_eq!(subjectsets(&reader, &viewers)?, [(team, Revision(12))]);
    Ok(())
}

#[test]
fn fre4_an_orphaned_fact_and_a_later_relation() -> TestResult {
    let (history, viewers, team) = orphaned()?;
    let history = history.declare(Revision(30), id(TEAM, MEMBER), code(THIS)?);
    let reader = at(&history, 35);
    assert_eq!(epoch(&reader, id(TEAM, MEMBER))?, Some(Revision(30)));
    assert_eq!(
        subjects(&reader, &viewers)?,
        [(Subject::Subjectset(team.clone()), Revision(12))]
    );

    let again = history.write(Revision(36), &viewers, &Subject::Subjectset(team.clone()));
    assert_eq!(
        subjects(&at(&again, 40), &viewers)?,
        [(Subject::Subjectset(team), Revision(36))]
    );
    Ok(())
}

#[test]
fn fre5_an_identity_that_looks_like_a_subjectset() -> TestResult {
    let viewers = set(FILE, "x", VIEWER);
    let lookalike = identity("team:eng#member");
    let team = set(TEAM, "eng", MEMBER);
    let history = History::default().write(Revision(10), &viewers, &lookalike);
    let reader = at(&history, 10);
    assert_eq!(subjectsets(&reader, &viewers)?, []);
    assert_eq!(
        written(&reader, &viewers, &Subject::Subjectset(team))?,
        None
    );
    assert_eq!(subjects(&reader, &viewers)?, [(lookalike, Revision(10))]);
    Ok(())
}

/// One subject of each kind under `file:x#viewer`.
fn mixed() -> (History, Subjectset, [Subject; 3]) {
    let viewers = set(FILE, "x", VIEWER);
    let stored = [
        identity("alice"),
        Subject::Subjectset(set(TEAM, "eng", MEMBER)),
        Subject::ResourceMember(resource(FILE, "y")),
    ];
    let history = stored.iter().fold(History::default(), |history, subject| {
        history.write(Revision(10), &viewers, subject)
    });
    (history, viewers, stored)
}

#[test]
fn every_kind_of_subject_is_given() -> TestResult {
    let (history, viewers, stored) = mixed();
    let reader = at(&history, 10);
    let given = subjects(&reader, &viewers)?;
    assert_eq!(given.len(), stored.len());
    for subject in &stored {
        assert!(given.contains(&(subject.clone(), Revision(10))));
        assert_eq!(written(&reader, &viewers, subject)?, Some(Revision(10)));
    }
    let team = set(TEAM, "eng", MEMBER);
    assert_eq!(subjectsets(&reader, &viewers)?, [(team, Revision(10))]);
    Ok(())
}

#[test]
fn retiring_one_fact_leaves_the_others() -> TestResult {
    let (history, viewers, [alice, team, resource]) = mixed();
    let reader = at(&history.retire(Revision(20), &viewers, &alice), 20);
    assert_eq!(subjects(&reader, &viewers)?.len(), 2);
    assert_eq!(written(&reader, &viewers, &alice)?, None);
    for kept in [team, resource] {
        assert_eq!(written(&reader, &viewers, &kept)?, Some(Revision(10)));
    }
    Ok(())
}

#[test]
fn fre6_a_list_that_cannot_be_read_whole() {
    let (history, viewers, [alice, ..]) = mixed();
    let failed = ReadError::Failed("the fourth page".into());
    let reader = at(&history, 10).fail_facts(&viewers, failed.clone());
    assert_eq!(subjects(&reader, &viewers), Err(failed.clone()));
    assert_eq!(subjectsets(&reader, &viewers), Err(failed.clone()));
    assert_eq!(written(&reader, &viewers, &alice), Err(failed));
}

#[test]
fn fre7_one_bad_item_in_a_list() {
    let (history, viewers, _) = mixed();
    let bad = ReadError::BadData("no revision".into());
    let reader = at(&history, 10).fail_facts(&viewers, bad.clone());
    assert_eq!(subjects(&reader, &viewers), Err(bad));
}

#[test]
fn fre8_nothing_stored() -> TestResult {
    let (history, ..) = mixed();
    let reader = at(&history, 10);
    for empty in [set(FILE, "never seen", VIEWER), set(FILE, "x", EDITOR)] {
        assert_eq!(subjects(&reader, &empty)?, []);
        assert_eq!(subjectsets(&reader, &empty)?, []);
        assert_eq!(written(&reader, &empty, &identity("alice"))?, None);
    }
    Ok(())
}

#[test]
fn fre9_one_write_two_facts() -> TestResult {
    let banned = set(FILE, "x", BANNED);
    let viewers = set(FILE, "x", VIEWER);
    let bob = identity("bob");
    let history = History::default()
        .write(Revision(5), &banned, &bob)
        .retire(Revision(10), &banned, &bob)
        .write(Revision(10), &viewers, &bob);

    let before = at(&history, 9);
    assert_eq!(written(&before, &banned, &bob)?, Some(Revision(5)));
    assert_eq!(written(&before, &viewers, &bob)?, None);

    let after = at(&history, 10);
    assert_eq!(written(&after, &banned, &bob)?, None);
    assert_eq!(written(&after, &viewers, &bob)?, Some(Revision(10)));
    Ok(())
}

#[test]
fn fre11_writes_stored_out_of_order() -> TestResult {
    let viewers = set(FILE, "x", VIEWER);
    let [alice, bob, carol] = [identity("alice"), identity("bob"), identity("carol")];
    let seven_then_five = History::default()
        .write(Revision(7), &viewers, &carol)
        .write(Revision(5), &viewers, &alice);
    let all = seven_then_five.clone().write(Revision(6), &viewers, &bob);

    let closed = [(alice.clone(), Revision(5))];
    assert_eq!(subjects(&at(&seven_then_five, 5), &viewers)?, closed);
    assert_eq!(subjects(&at(&all, 5), &viewers)?, closed);

    // 7 isn't closed before the write at 6 is stored, and nothing shows it.
    assert_eq!(written(&at(&seven_then_five, 7), &viewers, &bob)?, None);
    assert_eq!(written(&at(&all, 7), &viewers, &bob)?, Some(Revision(6)));
    Ok(())
}

const REVISIONS: std::ops::RangeInclusive<u64> = 1..=8;

#[derive(Clone, Debug)]
enum Event {
    Fact {
        at: u64,
        set: Subjectset,
        subject: Subject,
        written: bool,
    },
    /// `None` retires the relation.
    Relation {
        at: u64,
        id: RelationId,
        rewrite: Option<u32>,
    },
}

fn sets() -> [Subjectset; 2] {
    [set(FILE, "x", VIEWER), set(FILE, "x", EDITOR)]
}

/// An identity spelled like the subjectset is among them (FRG5).
fn all_subjects() -> [Subject; 4] {
    [
        identity("alice"),
        identity("team:eng#member"),
        Subject::Subjectset(set(TEAM, "eng", MEMBER)),
        Subject::ResourceMember(resource(TEAM, "eng")),
    ]
}

const RELATIONS: [RelationId; 2] = [
    RelationId {
        namespace: FILE,
        name: VIEWER,
    },
    RelationId {
        namespace: TEAM,
        name: VIEWER,
    },
];

/// Events in no particular order, with at most one for a relation at a revision.
fn events() -> impl Strategy<Value = Vec<Event>> {
    let facts = collection::vec(
        (
            REVISIONS,
            select(sets().to_vec()),
            select(all_subjects().to_vec()),
            any::<bool>(),
        ),
        0..24,
    );
    let relations = collection::btree_map(
        (REVISIONS, select(RELATIONS.to_vec())),
        proptest::option::of(any::<u32>()),
        0..12,
    );
    (facts, relations)
        .prop_map(|(facts, relations)| {
            let facts = facts
                .into_iter()
                .map(|(at, set, subject, written)| Event::Fact {
                    at,
                    set,
                    subject,
                    written,
                });
            let relations = relations
                .into_iter()
                .map(|((at, id), rewrite)| Event::Relation { at, id, rewrite });
            facts.chain(relations).collect::<Vec<_>>()
        })
        .prop_shuffle()
}

fn history(events: &[Event]) -> Result<History, ReadError> {
    events
        .iter()
        .try_fold(History::default(), |history, event| {
            Ok(match event {
                Event::Fact {
                    at,
                    set,
                    subject,
                    written: true,
                } => history.write(Revision(*at), set, subject),
                Event::Fact {
                    at, set, subject, ..
                } => history.retire(Revision(*at), set, subject),
                Event::Relation {
                    at,
                    id,
                    rewrite: Some(word),
                } => history.declare(Revision(*at), *id, code(&[2, *word])?),
                Event::Relation { at, id, .. } => history.retire_relation(Revision(*at), *id),
            })
        })
}

/// The document's definition: the latest write by `revision`, unless a
/// retirement comes at or after it.
fn expected_written(
    events: &[Event],
    set: &Subjectset,
    subject: &Subject,
    revision: u64,
) -> Option<Revision> {
    let latest = |wanted: bool| {
        let times = events.iter().filter_map(|event| match event {
            Event::Fact {
                at,
                set: of,
                subject: bound,
                written,
            } if *at <= revision && of == set && bound == subject && *written == wanted => {
                Some(*at)
            }
            _ => None,
        });
        times.max()
    };
    latest(true)
        .filter(|written| latest(false) < Some(*written))
        .map(Revision)
}

/// The versions since the last retirement: the first gives the epoch, and the
/// last the rewrite.
fn expected_relation(
    events: &[Event],
    id: RelationId,
    revision: u64,
) -> Result<Option<Relation>, ReadError> {
    let changes = events.iter().filter_map(|event| match event {
        Event::Relation {
            at,
            id: of,
            rewrite,
        } if *at <= revision && *of == id => Some((*at, *rewrite)),
        _ => None,
    });
    let changes: Vec<_> = changes.collect();
    let retired = changes
        .iter()
        .filter(|(_, rewrite)| rewrite.is_none())
        .map(|(at, _)| *at)
        .max();
    let versions = changes
        .iter()
        .filter(|(at, _)| Some(*at) > retired)
        .filter_map(|(at, rewrite)| rewrite.map(|word| (*at, word)));
    let (Some((epoch, _)), Some((_, word))) = (versions.clone().min(), versions.max()) else {
        return Ok(None);
    };
    Ok(Some(Relation {
        id,
        epoch: Revision(epoch),
        rewrite: code(&[2, word])?,
    }))
}

proptest! {
    #[test]
    fn the_reader_gives_what_the_history_says(events in events()) {
        let history = history(&events)?;
        for revision in 0..=9 {
            let reader = at(&history, revision);
            for set in sets() {
                let mut expected = Vec::new();
                for subject in all_subjects() {
                    let when = expected_written(&events, &set, &subject, revision);
                    prop_assert_eq!(written(&reader, &set, &subject)?, when);
                    expected.extend(when.map(|when| (subject, when)));
                }
                let nested: Vec<_> = expected
                    .iter()
                    .filter_map(|(subject, when)| match subject {
                        Subject::Subjectset(nested) => Some((nested.clone(), *when)),
                        _ => None,
                    })
                    .collect();
                let mut given = subjects(&reader, &set)?;
                given.sort();
                expected.sort();
                prop_assert_eq!(given, expected);
                prop_assert_eq!(subjectsets(&reader, &set)?, nested);
            }
            for id in RELATIONS {
                let expected = expected_relation(&events, id, revision)?;
                prop_assert_eq!(relation(&reader, id)?, expected);
            }
        }
    }
}

#[test]
fn an_error_says_which_kind_it_is() {
    assert_eq!(
        ReadError::Failed("timeout".into()).to_string(),
        "failed read: timeout"
    );
    assert_eq!(
        ReadError::BadData("cut short".into()).to_string(),
        "bad data: cut short"
    );
}

#[test]
fn names_and_bytecode_give_back_what_they_were_built_from() -> TestResult {
    assert_eq!(Identity::new("team:eng#member").as_str(), "team:eng#member");
    assert_eq!(ResourceId::new("a#b:c").as_str(), "a#b:c");
    assert_eq!(code(&[2, 5])?.words(), [2, 5]);
    Ok(())
}
