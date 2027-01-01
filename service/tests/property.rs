mod common;

use common::{
    FakeEvents, Mode, World, checkers, excluded, identity, question, request, set, world,
};
use proptest::{option, prelude::*, sample::select};
use sungma_check::{
    Decision, Question, ReadError, Revision, Subjectset, Verdict,
    testkit::{down, garbled},
};
use sungma_check_service::{Answer, Filtered, RequestRecord};
use tokio::runtime::Builder;

#[derive(Clone, Copy, Debug)]
struct Span {
    written: u64,
    retired: Option<u64>,
}

impl Span {
    fn holds(&self, at: u64) -> bool {
        self.written <= at && self.retired.is_none_or(|retired| at < retired)
    }
}

fn span() -> impl Strategy<Value = Option<Span>> {
    option::of((1..20_u64, option::of(1..10_u64))).prop_map(|drawn| {
        drawn.map(|(written, after)| Span {
            written,
            retired: after.map(|after| written + after),
        })
    })
}

#[derive(Clone, Debug)]
struct Case {
    head: Result<Revision, ReadError>,
    floor: Option<u64>,
    of_relation: Option<Span>,
    of_namespace: Option<Span>,
    out_of_relation: Option<Span>,
    out_of_namespace: Option<Span>,
    out_of_all: Option<Span>,
    subject: Option<Span>,
    again: Option<(u64, u64)>,
    checkers_unread: Option<ReadError>,
    relation_unread: Option<ReadError>,
    question_unread: Option<ReadError>,
    mode: Mode,
}

fn rarely() -> impl Strategy<Value = Option<ReadError>> {
    option::weighted(0.1, select(vec![down(), garbled()]))
}

fn case() -> impl Strategy<Value = Case> {
    let head = prop_oneof![
        9 => (1..25_u64).prop_map(|head| Ok(Revision(head))),
        1 => select(vec![Err(down()), Err(garbled())]),
    ];
    let again = option::of((2..12_u64, 1..8_u64))
        .prop_map(|drawn| drawn.map(|(retired, after)| (retired, retired + after)));
    let mode = prop_oneof![
        7 => Just(Mode::Records),
        1 => Just(Mode::Fails),
        1 => Just(Mode::NeverAnswers),
        1 => Just(Mode::RecordsAndNeverAnswers),
    ];
    (
        (head, option::weighted(0.3, 1..25_u64), again, mode),
        (span(), span(), span(), span(), span(), span()),
        (rarely(), rarely(), rarely()),
    )
        .prop_map(|((head, floor, again, mode), spans, unread)| Case {
            head,
            floor,
            of_relation: spans.0,
            of_namespace: spans.1,
            out_of_relation: spans.2,
            out_of_namespace: spans.3,
            out_of_all: spans.4,
            subject: spans.5,
            again,
            checkers_unread: unread.0,
            relation_unread: unread.1,
            question_unread: unread.2,
            mode,
        })
}

fn holds(span: Option<Span>, at: u64) -> bool {
    span.is_some_and(|span| span.holds(at))
}

impl Case {
    fn live_epoch(&self, at: u64) -> Option<u64> {
        match self.again {
            Some((_, again)) if again <= at => Some(again),
            Some((retired, _)) if retired <= at => None,
            _ => Some(1),
        }
    }

    fn is_checker(&self, at: u64) -> bool {
        let Some(epoch) = self.live_epoch(at) else {
            return false;
        };
        let first = epoch == 1;
        let named = first && holds(self.of_relation, at) || holds(self.of_namespace, at);
        let out = first && holds(self.out_of_relation, at)
            || holds(self.out_of_namespace, at)
            || holds(self.out_of_all, at);
        named && !out
    }

    fn is_member(&self, at: u64) -> bool {
        let epoch = self.live_epoch(at);
        let counts = |span: Span| epoch.is_some_and(|epoch| epoch <= span.written);
        self.subject
            .is_some_and(|span| span.holds(at) && counts(span))
    }

    fn all_reads(&self) -> bool {
        let unread = [
            &self.checkers_unread,
            &self.relation_unread,
            &self.question_unread,
        ];
        unread.iter().all(|error| error.is_none())
    }

    fn world(&self) -> Result<World, ReadError> {
        let asked = set("file", "x", "viewer");
        let mut world = world()?;
        if let Some((retired, again)) = self.again {
            world = world
                .retire_relation(retired, "file", "viewer")
                .declare(again, "file", "viewer")?;
        }
        let facts: [(Option<Span>, Subjectset, &str); 6] = [
            (self.of_relation, checkers("file/viewer@1"), "billing"),
            (self.of_namespace, checkers("file@1"), "billing"),
            (self.out_of_relation, excluded("file/viewer@1"), "billing"),
            (self.out_of_namespace, excluded("file@1"), "billing"),
            (self.out_of_all, excluded("sungma"), "billing"),
            (self.subject, asked, "bob"),
        ];
        for (span, set, subject) in facts {
            let Some(span) = span else { continue };
            world = world.write(span.written, set, identity(subject));
            if let Some(retired) = span.retired {
                world = world.retire(retired, set, identity(subject));
            }
        }
        if let Some(error) = self.checkers_unread.clone() {
            world = world.fail_facts(checkers("file/viewer@1"), error);
        }
        if let Some(error) = self.relation_unread.clone() {
            world = world.fail_relation("file", "viewer", error);
        }
        if let Some(error) = self.question_unread.clone() {
            world = world.fail_facts(asked, error);
        }
        Ok(world.with_head(self.head.clone()))
    }
}

fn failed(error: impl std::fmt::Display) -> TestCaseError {
    TestCaseError::fail(error.to_string())
}

fn answered(case: &Case) -> Result<(Answer, Vec<RequestRecord>), TestCaseError> {
    let events = FakeEvents::new(case.mode);
    let service = case.world().map_err(failed)?.serve(events.clone());
    let asked = Question {
        floor: case.floor.map(Revision),
        ..question("file", "x", "viewer", "bob")
    };
    let runtime = Builder::new_current_thread()
        .enable_time()
        .start_paused(true)
        .build()
        .map_err(failed)?;
    let answered = runtime.block_on(service.answer(request("billing", asked)));
    let kept = events.kept().into_iter().map(|event| event.data);
    Ok((answered.answer, kept.collect()))
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(2000))]

    #[test]
    fn a_verdict_comes_only_to_a_checker_and_with_its_event_recorded(case in case()) {
        let (answer, kept) = answered(&case)?;
        let verdict = match answer {
            Answer::Member(revision) => Some((revision, true)),
            Answer::NotMember(revision) => Some((revision, false)),
            Answer::Error { .. } | Answer::Refused => None,
        };
        if let Some((revision, member)) = verdict {
            prop_assert_eq!(Ok(revision), case.head.clone());
            prop_assert!(case.floor.is_none_or(|floor| floor <= revision.0));
            prop_assert!(case.is_checker(revision.0));
            prop_assert_eq!(member, case.is_member(revision.0));
            prop_assert_eq!(case.mode, Mode::Records);
            prop_assert_eq!(kept.len(), 1);
            let recorded = kept.first().and_then(|event| event.result.clone());
            let agrees = matches!(
                recorded,
                Some(Ok(Decision { revision: at, verdict, .. }))
                    if at == revision && matches!(verdict, Verdict::Member(_)) == member
            );
            prop_assert!(agrees);
        }
    }

    #[test]
    fn with_every_read_and_event_working_the_answer_follows_the_facts(
        case in case().prop_filter("a read fails", Case::all_reads)
    ) {
        let case = Case { mode: Mode::Records, ..case };
        let (answer, kept) = answered(&case)?;
        let expected = match &case.head {
            Ok(head) if case.floor.is_none_or(|floor| floor <= head.0) => {
                if !case.is_checker(head.0) {
                    Answer::Refused
                } else if case.is_member(head.0) {
                    Answer::Member(*head)
                } else {
                    Answer::NotMember(*head)
                }
            }
            Ok(_) | Err(ReadError::Failed(_)) => Answer::Error { retry: true },
            Err(ReadError::BadData(_)) => Answer::Error { retry: false },
        };
        prop_assert_eq!(answer, expected);
        prop_assert_eq!(kept.len(), 1);
        for event in kept {
            let let_through = matches!(
                event.filter,
                None | Some(Filtered::Checked(Ok(Decision {
                    verdict: Verdict::Member(_),
                    ..
                })))
            );
            prop_assert_eq!(event.result.is_some(), let_through);
        }
    }
}
