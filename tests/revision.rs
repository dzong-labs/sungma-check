use proptest::prelude::*;
use sungma_check::{
    Bytecode, DepthLimit, HeadReader, Identity, NameId, NamespaceId, NoRevision, ReadError,
    RelationId, Resource, ResourceId, Revision, Subject, Subjectset, Verdict, evaluate,
    head_revision,
    testkit::{History, MemoryReader, spin_on},
};

type TestResult = Result<(), Box<dyn std::error::Error>>;

struct Store(Result<Revision, ReadError>);

impl HeadReader for Store {
    async fn head(&self) -> Result<Revision, ReadError> {
        self.0.clone()
    }
}

fn choose(reply: Result<Revision, ReadError>, floor: Option<u64>) -> Result<Revision, NoRevision> {
    spin_on(head_revision(&Store(reply), floor.map(Revision)))
}

fn bob_removed_at_20(revision: Revision) -> Result<Verdict, Box<dyn std::error::Error>> {
    let id = RelationId {
        namespace: NamespaceId(1),
        name: NameId(1),
    };
    let viewer = Subjectset {
        resource: Resource {
            namespace: id.namespace,
            id: ResourceId::new("x"),
        },
        relation: id.name,
    };
    let bob = Subject::Identity(Identity::new("bob"));
    let history = History::default()
        .declare(Revision(1), id, Bytecode::new([1])?)
        .write(Revision(5), &viewer, &bob)
        .retire(Revision(20), &viewer, &bob);
    let reader = MemoryReader::new(&history, revision);
    let limit = DepthLimit::default();
    Ok(spin_on(evaluate(&reader, &reader, &viewer, &bob, limit))?)
}

#[test]
fn e20_a_floor_ahead_of_the_head() {
    let ahead = choose(Ok(Revision(10)), Some(11));
    assert_eq!(ahead, Err(NoRevision::FloorAhead { head: Revision(10) }));
    assert!(ahead.is_err_and(|error| error.retry()));
    assert_eq!(choose(Ok(Revision(11)), Some(11)), Ok(Revision(11)));
}

#[test]
fn e21_no_floor() -> TestResult {
    let revision = choose(Ok(Revision(20)), None)?;
    assert_eq!(revision, Revision(20));
    assert_eq!(bob_removed_at_20(revision)?, Verdict::NotMember);
    Ok(())
}

#[test]
fn e40_a_floor_kept_with_a_file() -> TestResult {
    let floor = Revision(10);
    assert!(matches!(bob_removed_at_20(floor)?, Verdict::Member(_)));
    let revision = choose(Ok(Revision(30)), Some(floor.0))?;
    assert_eq!(revision, Revision(30));
    assert_eq!(bob_removed_at_20(revision)?, Verdict::NotMember);
    Ok(())
}

#[test]
fn e46_the_head_cannot_be_read() {
    let down = ReadError::Failed("down".into());
    let garbled = ReadError::BadData("garbled".into());
    for floor in [None, Some(10)] {
        for (error, retry) in [(&down, true), (&garbled, false)] {
            let unread = choose(Err(error.clone()), floor);
            assert_eq!(unread, Err(NoRevision::HeadUnread(error.clone())));
            assert!(unread.is_err_and(|error| error.retry() == retry));
        }
    }
}

#[test]
fn an_error_says_what_went_wrong() {
    assert_eq!(
        NoRevision::FloorAhead { head: Revision(1) }.to_string(),
        "the floor is ahead of the head revision"
    );
    assert_eq!(
        NoRevision::HeadUnread(ReadError::Failed("down".into())).to_string(),
        "the head revision: failed read: down"
    );
}

#[test]
fn asking_can_move_between_threads() {
    fn moves<T: Send>(_: &T) {}
    moves(&head_revision(&Store(Ok(Revision(1))), None));
}

proptest! {
    #[test]
    fn the_head_is_read_at_unless_the_floor_is_ahead(
        head in any::<u64>().prop_map(Revision),
        floor in proptest::option::of(any::<u64>()),
    ) {
        match choose(Ok(head), floor) {
            Ok(revision) => {
                prop_assert_eq!(revision, head);
                prop_assert!(floor.is_none_or(|floor| floor <= head.0));
            }
            Err(error) => {
                prop_assert_eq!(error, NoRevision::FloorAhead { head });
                prop_assert!(floor.is_some_and(|floor| floor > head.0));
            }
        }
    }
}
