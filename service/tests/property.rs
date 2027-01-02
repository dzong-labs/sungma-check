mod common;

use common::{
    FakeEvents, Mode, World, about_bob, checkers, excluded, identity, request, set, world,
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
    heads: [Result<Revision, ReadError>; 3],
    floor: Option<u64>,
    of_relation: Option<Span>,
    of_namespace: Option<Span>,
    out_of_relation: Option<Span>,
    out_of_namespace: Option<Span>,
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
    let heads = (1..25_u64, 0..6_u64, 0..6_u64, rarely(), rarely(), rarely()).prop_map(
        |(first, then, last, epoch, filter, question)| {
            let read = |head, error: Option<ReadError>| error.map_or(Ok(Revision(head)), Err);
            [
                read(first, epoch),
                read(first + then, filter),
                read(first + then + last, question),
            ]
        },
    );
    let again = option::of((2..12_u64, 1..8_u64))
        .prop_map(|drawn| drawn.map(|(retired, after)| (retired, retired + after)));
    let mode = prop_oneof![
        7 => Just(Mode::Records),
        1 => Just(Mode::Fails),
        1 => Just(Mode::NeverAnswers),
        1 => Just(Mode::RecordsAndNeverAnswers),
    ];
    (
        (heads, option::weighted(0.3, 1..35_u64), again, mode),
        (span(), span(), span(), span(), span()),
        (rarely(), rarely(), rarely()),
    )
        .prop_map(|((heads, floor, again, mode), spans, unread)| Case {
            heads,
            floor,
            of_relation: spans.0,
            of_namespace: spans.1,
            out_of_relation: spans.2,
            out_of_namespace: spans.3,
            subject: spans.4,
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

    fn is_checker(&self, epoch: u64, at: u64) -> bool {
        let first = epoch == 1;
        let through_namespace = holds(self.of_namespace, at) && !holds(self.out_of_namespace, at);
        let named = first && holds(self.of_relation, at) || through_namespace;
        let out = first && holds(self.out_of_relation, at);
        named && !out
    }

    fn lets_through(&self) -> Result<bool, ReadError> {
        let [epoch, filter, _] = &self.heads;
        let Some(epoch) = self.live_epoch(epoch.clone()?.0) else {
            return Ok(false);
        };
        Ok(self.is_checker(epoch, filter.clone()?.0))
    }

    fn expected(&self) -> Result<Answer, ReadError> {
        if !self.lets_through()? {
            return Ok(Answer::Refused);
        }
        let [_, _, question] = &self.heads;
        let head = question.clone()?;
        Ok(if self.floor.is_some_and(|floor| head.0 < floor) {
            Answer::FloorAhead
        } else if self.is_member(head.0) {
            Answer::Member(head)
        } else {
            Answer::NotMember(head)
        })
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
        let facts: [(Option<Span>, Subjectset, &str); 5] = [
            (self.of_relation, checkers("file/viewer@1"), "billing"),
            (self.of_namespace, checkers("file@1"), "billing"),
            (self.out_of_relation, excluded("file/viewer@1"), "billing"),
            (self.out_of_namespace, excluded("file@1"), "billing"),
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
        Ok(world.with_heads(self.heads.to_vec()))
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
        ..about_bob()
    };
    let runtime = Builder::new_current_thread()
        .enable_time()
        .start_paused(true)
        .build()
        .map_err(failed)?;
    let answered = runtime.block_on(service.answer(request("billing", asked)));
    let kept = events.kept().into_iter().map(|event| event.data);
    Ok((answered, kept.collect()))
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(2000))]

    #[test]
    fn a_verdict_comes_only_to_a_checker_and_with_its_event_recorded(case in case()) {
        let (answer, kept) = answered(&case)?;
        let verdict = match answer {
            Answer::Member(revision) => Some((revision, true)),
            Answer::NotMember(revision) => Some((revision, false)),
            Answer::FloorAhead | Answer::Unavailable | Answer::Failed | Answer::Refused => None,
        };
        if case.mode != Mode::Records {
            prop_assert!(matches!(answer, Answer::Unavailable | Answer::Refused));
        }
        if let Some((revision, member)) = verdict {
            let [_, filter, question] = &case.heads;
            prop_assert_eq!(Ok(revision), question.clone());
            prop_assert!(filter.as_ref().is_ok_and(|filter| *filter <= revision));
            prop_assert!(case.floor.is_none_or(|floor| floor <= revision.0));
            prop_assert_eq!(case.lets_through(), Ok(true));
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
        let expected = case.expected().unwrap_or_else(|error| match error {
            ReadError::Failed(_) => Answer::Unavailable,
            _ => Answer::Failed,
        });
        prop_assert_eq!(answer, expected);
        prop_assert_eq!(kept.len(), 1);
        for event in kept {
            let let_through = matches!(
                event.filter,
                Filtered::Checked {
                    result: Ok(Decision {
                        verdict: Verdict::Member(_),
                        ..
                    }),
                    ..
                }
            );
            prop_assert_eq!(event.result.is_some(), let_through);
        }
    }
}
