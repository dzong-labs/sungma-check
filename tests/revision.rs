use std::{
    future::poll_fn,
    pin::pin,
    sync::{Arc, Mutex, MutexGuard, PoisonError},
    task::{Context, Poll, Waker},
    time::Duration,
};

use proptest::{collection, prelude::*};
use sungma_check::{
    Bytecode, DepthLimit, Identity, LatestReader, NameId, NamespaceId, NoRevision, ReadError,
    RelationId, Resource, ResourceId, Revision, RevisionChooser, Subject, Subjectset, Timer,
    Verdict, evaluate,
    testkit::{History, MemoryReader, spin_on},
};

type TestResult = Result<(), Box<dyn std::error::Error>>;

const MAX_AGE: u64 = 10;

#[derive(Default)]
struct State {
    now: u64,
    latest: u64,
    failure: Option<ReadError>,
    asks: usize,
    slow_before: u64,
    slow_after: u64,
    held: bool,
}

#[derive(Clone, Default)]
struct World(Arc<Mutex<State>>);

impl World {
    fn state(&self) -> MutexGuard<'_, State> {
        self.0.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn at(latest: u64) -> Self {
        let world = Self::default();
        world.state().latest = latest;
        world
    }

    fn chooser(&self) -> RevisionChooser<Self, Self> {
        RevisionChooser::new(self.clone(), self.clone(), Duration::from_secs(MAX_AGE))
    }
}

impl Timer for World {
    fn elapsed_including_sleep(&self) -> Duration {
        Duration::from_secs(self.state().now)
    }
}

impl LatestReader for World {
    async fn latest(&self) -> Result<Revision, ReadError> {
        let answer = {
            let mut state = self.state();
            state.asks += 1;
            state.now += state.slow_before;
            let answer = state
                .failure
                .clone()
                .map_or(Ok(Revision(state.latest)), Err);
            state.now += state.slow_after;
            answer
        };
        poll_fn(|_| {
            if self.state().held {
                Poll::Pending
            } else {
                Poll::Ready(())
            }
        })
        .await;
        answer
    }
}

fn choose(
    chooser: &RevisionChooser<World, World>,
    floor: Option<u64>,
) -> Result<Revision, NoRevision> {
    spin_on(chooser.choose(floor.map(Revision)))
}

fn down() -> ReadError {
    ReadError::Failed("down".into())
}

struct Removal {
    history: History,
    viewer: Subjectset,
    bob: Subject,
}

fn bob_removed_at_20() -> Result<Removal, ReadError> {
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
    Ok(Removal {
        history,
        viewer,
        bob,
    })
}

impl Removal {
    fn check(&self, revision: Revision) -> Result<Verdict, sungma_check::EvaluationError> {
        let reader = MemoryReader::new(&self.history, revision);
        spin_on(evaluate(
            &reader,
            &reader,
            &self.viewer,
            &self.bob,
            DepthLimit::default(),
        ))
    }
}

#[test]
fn e20_a_floor_ahead_of_the_latest() {
    let world = World::at(10);
    let chooser = world.chooser();
    let ahead = choose(&chooser, Some(11));
    assert_eq!(ahead, Err(NoRevision::FloorAhead));
    assert!(ahead.is_err_and(|error| error.retry()));
    world.state().latest = 11;
    assert_eq!(choose(&chooser, Some(11)), Ok(Revision(11)));
}

#[test]
fn e21_no_floor() {
    let world = World::at(4);
    let chooser = world.chooser();
    assert_eq!(choose(&chooser, None), Ok(Revision(4)));
    world.state().latest = 5;
    assert_eq!(choose(&chooser, None), Ok(Revision(5)));
}

#[test]
fn e40_a_floor_kept_with_a_file() -> TestResult {
    let removal = bob_removed_at_20()?;
    let world = World::at(30);
    let chooser = world.chooser();
    choose(&chooser, None)?;
    let revision = choose(&chooser, Some(10))?;
    assert_eq!(revision, Revision(30));
    assert!(matches!(removal.check(Revision(10))?, Verdict::Member(_)));
    assert_eq!(removal.check(revision)?, Verdict::NotMember);
    assert_eq!(world.state().asks, 1);
    Ok(())
}

#[test]
fn e46_a_process_that_stopped_hearing() -> TestResult {
    let removal = bob_removed_at_20()?;
    let world = World::at(10);
    let chooser = world.chooser();
    choose(&chooser, None)?;
    {
        let mut state = world.state();
        state.latest = 20;
        state.now = 3600;
        state.failure = Some(down());
    }
    let unread = choose(&chooser, Some(10));
    assert_eq!(unread, Err(NoRevision::LatestUnread(down())));
    assert!(unread.is_err_and(|error| error.retry()));
    world.state().failure = None;
    let revision = choose(&chooser, Some(10))?;
    assert_eq!(removal.check(revision)?, Verdict::NotMember);
    Ok(())
}

#[test]
fn a_process_that_never_asked_asks() {
    let world = World::at(10);
    let chooser = world.chooser();
    chooser.hear(Revision(9));
    assert_eq!(choose(&chooser, Some(9)), Ok(Revision(10)));
    assert_eq!(world.state().asks, 1);
}

#[test]
fn an_answer_serves_until_it_is_older_than_the_maximum() {
    let world = World::at(10);
    let chooser = world.chooser();
    assert_eq!(choose(&chooser, Some(1)), Ok(Revision(10)));
    world.state().latest = 20;
    world.state().now = MAX_AGE;
    assert_eq!(choose(&chooser, Some(1)), Ok(Revision(10)));
    world.state().now = MAX_AGE + 1;
    assert_eq!(choose(&chooser, Some(1)), Ok(Revision(20)));
}

#[test]
fn the_age_counts_from_before_the_store_was_asked() {
    let world = World::at(10);
    let chooser = world.chooser();
    world.state().slow_after = MAX_AGE + 1;
    assert_eq!(choose(&chooser, Some(1)), Ok(Revision(10)));
    world.state().latest = 20;
    assert_eq!(choose(&chooser, Some(1)), Ok(Revision(20)));
}

#[test]
fn hearing_of_a_revision_does_not_make_the_age_start_again() {
    let world = World::at(10);
    let chooser = world.chooser();
    assert_eq!(choose(&chooser, Some(1)), Ok(Revision(10)));
    world.state().now = MAX_AGE;
    chooser.hear(Revision(15));
    chooser.hear(Revision(12));
    assert_eq!(choose(&chooser, Some(15)), Ok(Revision(15)));
    world.state().latest = 20;
    world.state().now = MAX_AGE + 1;
    assert_eq!(choose(&chooser, Some(15)), Ok(Revision(20)));
}

#[test]
fn an_answer_behind_what_is_known_takes_nothing_back() {
    let world = World::at(10);
    let chooser = world.chooser();
    chooser.hear(Revision(15));
    assert_eq!(choose(&chooser, None), Ok(Revision(15)));
    assert_eq!(choose(&chooser, Some(15)), Ok(Revision(15)));
}

#[test]
fn a_failed_ask_is_not_an_ask() {
    let world = World::at(10);
    let chooser = world.chooser();
    chooser.hear(Revision(10));
    world.state().failure = Some(down());
    for _ in 0..2 {
        assert_eq!(
            choose(&chooser, Some(1)),
            Err(NoRevision::LatestUnread(down()))
        );
    }
    assert_eq!(world.state().asks, 2);
}

#[test]
fn a_latest_that_cannot_be_read_as_one_is_not_worth_a_retry() {
    let world = World::at(10);
    let garbled = ReadError::BadData("garbled".into());
    world.state().failure = Some(garbled.clone());
    let unread = choose(&world.chooser(), None);
    assert_eq!(unread, Err(NoRevision::LatestUnread(garbled)));
    assert!(unread.is_err_and(|error| !error.retry()));
}

#[test]
fn an_error_says_what_went_wrong() {
    assert_eq!(
        NoRevision::FloorAhead.to_string(),
        "the floor is ahead of the latest revision"
    );
    assert_eq!(
        NoRevision::LatestUnread(down()).to_string(),
        "the latest revision: failed read: down"
    );
}

#[test]
fn a_late_answer_to_an_older_ask_takes_nothing_back() {
    let world = World::at(10);
    let chooser = world.chooser();
    world.state().held = true;
    let mut context = Context::from_waker(Waker::noop());
    let mut older = pin!(chooser.choose(None));
    assert!(older.as_mut().poll(&mut context).is_pending());
    world.state().latest = 20;
    world.state().now = MAX_AGE;
    world.state().held = false;
    assert_eq!(spin_on(chooser.choose(None)), Ok(Revision(20)));
    assert_eq!(
        older.as_mut().poll(&mut context),
        Poll::Ready(Ok(Revision(20)))
    );
    world.state().now = MAX_AGE + 1;
    assert_eq!(spin_on(chooser.choose(Some(Revision(1)))), Ok(Revision(20)));
    assert_eq!(world.state().asks, 2);
}

#[test]
fn choosing_can_move_between_threads() {
    fn moves<T: Send>(_: &T) {}
    let world = World::at(1);
    let chooser = world.chooser();
    moves(&chooser.choose(None));
}

#[derive(Clone, Debug)]
enum Event {
    Pass(u64),
    Write(u64),
    Hear,
    Slow(u64, u64),
    Down(bool),
    Check(Option<u64>),
}

fn event() -> impl Strategy<Value = Event> {
    prop_oneof![
        3 => (0..8_u64).prop_map(Event::Pass),
        3 => (1..4_u64).prop_map(Event::Write),
        1 => Just(Event::Hear),
        1 => (0..6_u64, 0..6_u64).prop_map(|(before, after)| Event::Slow(before, after)),
        1 => any::<bool>().prop_map(Event::Down),
        6 => proptest::option::weighted(0.8, 0..40_u64).prop_map(Event::Check),
    ]
}

proptest! {
    #[test]
    fn the_choice_keeps_g4(events in collection::vec(event(), 1..60)) {
        let world = World::default();
        let chooser = world.chooser();
        let mut acknowledged: Vec<(u64, u64)> = Vec::new();
        let mut newest = 0;
        let mut asked: Option<u64> = None;
        for event in events {
            match event {
                Event::Pass(time) => world.state().now += time,
                Event::Write(step) => {
                    let mut state = world.state();
                    state.latest += step;
                    acknowledged.push((state.latest, state.now));
                }
                Event::Hear => {
                    newest = world.state().latest;
                    chooser.hear(Revision(newest));
                }
                Event::Slow(before, after) => {
                    let mut state = world.state();
                    state.slow_before = before;
                    state.slow_after = after;
                }
                Event::Down(is_down) => world.state().failure = is_down.then(down),
                Event::Check(floor) => {
                    let (start, latest, is_down, asks) = {
                        let state = world.state();
                        (state.now, state.latest, state.failure.is_some(), state.asks)
                    };
                    let must_ask = floor.is_none_or(|floor| floor > newest)
                        || asked.is_none_or(|asked| start - asked > MAX_AGE);
                    let chosen = choose(&chooser, floor);
                    prop_assert_eq!(world.state().asks - asks, usize::from(must_ask));
                    if must_ask && !is_down {
                        newest = latest;
                        asked = Some(start);
                    }
                    match chosen {
                        Ok(Revision(revision)) => {
                            prop_assert!(!(must_ask && is_down));
                            prop_assert_eq!(revision, newest);
                            prop_assert!(floor.is_none_or(|floor| floor <= revision));
                            let slack = floor.map_or(0, |_| MAX_AGE);
                            for (written, at) in &acknowledged {
                                prop_assert!(at + slack >= start || *written <= revision);
                            }
                        }
                        Err(NoRevision::FloorAhead) => {
                            prop_assert!(!is_down);
                            prop_assert!(floor.is_some_and(|floor| floor > latest));
                        }
                        Err(NoRevision::LatestUnread(_)) => prop_assert!(must_ask && is_down),
                    }
                }
            }
        }
    }
}
