mod common;

use common::{
    FakeEvents, TestResult, World, about_bob, billing_checks, checked, checkers, error, excluded,
    fact, identity, not_member, question, request, set, world,
};
use sungma_check::{
    Decision, NamedSubject, Question, ReadError, Reason, Revision, Subject, Verdict,
    testkit::{down, garbled},
};
use sungma_check_service::{Answer, Checked, Filtered, RequestRecord};

async fn ask(world: &World, caller: &str, question: Question) -> (Answer, Option<RequestRecord>) {
    let events = FakeEvents::default();
    let answered = world
        .serve(events.clone())
        .answer(request(caller, question))
        .await;
    assert_eq!(answered.unrecorded, None);
    let mut kept = events.kept();
    assert_eq!(kept.len(), 1);
    (answered.answer, kept.pop().map(|event| event.data))
}

#[tokio::test]
async fn e42_a_checker_of_one_relation_gets_answers_about_no_other() -> TestResult {
    let world = world()?.write(2, checkers("invoice/viewer@1"), identity("billing"));
    let (answer, _) = ask(&world, "billing", question("invoice", "7", "viewer", "bob")).await;
    assert_eq!(answer, Answer::NotMember(Revision(10)));
    for other in [question("invoice", "7", "payer", "bob"), about_bob()] {
        let (answer, event) = ask(&world, "billing", other).await;
        assert_eq!(answer, Answer::Refused);
        let event = event.ok_or("no event")?;
        assert_eq!(event.filter, checked(Ok(not_member(10))));
        assert_eq!(event.result, None);
    }
    Ok(())
}

fn mallory_removed() -> Result<World, ReadError> {
    let viewer = checkers("file/viewer@1");
    Ok(world()?
        .write(2, viewer, identity("mallory"))
        .retire(101, viewer, identity("mallory"))
        .write(102, set("file", "x", "viewer"), identity("bob")))
}

fn heads(world: &World, heads: [u64; 3]) -> World {
    world.with_heads(heads.map(|head| Ok(Revision(head))).to_vec())
}

#[tokio::test]
async fn e31_a_caller_removed_before_its_request_is_refused() -> TestResult {
    let world = mallory_removed()?;
    let (before, _) = ask(&world.at(100), "mallory", about_bob()).await;
    assert_eq!(before, Answer::NotMember(Revision(100)));
    for head in [101, 102] {
        for floor in [None, Some(Revision(100))] {
            let asked = Question {
                floor,
                ..about_bob()
            };
            let (after, event) = ask(&world.at(head), "mallory", asked).await;
            assert_eq!(after, Answer::Refused);
            let event = event.ok_or("no event")?;
            assert_eq!(event.filter, checked(Ok(not_member(head))));
            assert_eq!(event.result, None);
        }
    }
    Ok(())
}

#[tokio::test]
async fn e31_a_caller_removed_between_the_checks_gets_that_one_answer() -> TestResult {
    let world = mallory_removed()?;
    let events = FakeEvents::default();
    let service = heads(&world, [100, 100, 102]).serve(events.clone());
    let asked = || request("mallory", about_bob());
    let first = service.answer(asked()).await;
    assert_eq!(first.answer, Answer::Member(Revision(102)));
    let second = service.answer(asked()).await;
    assert_eq!(second.answer, Answer::Refused);
    let kept = events.kept();
    let event = &kept.first().ok_or("no event")?.data;
    let revision = |result: &Checked| result.as_ref().ok().map(|found| found.revision);
    let Filtered::Checked { result: filter, .. } = &event.filter else {
        return Err("the filter asked nothing".into());
    };
    assert_eq!(revision(filter), Some(Revision(100)));
    assert_eq!(
        event.result.as_ref().and_then(revision),
        Some(Revision(102))
    );
    Ok(())
}

#[tokio::test]
async fn e31_a_caller_removed_before_the_first_check_is_refused() -> TestResult {
    let world = heads(&mallory_removed()?, [100, 101, 102]);
    let (answer, _) = ask(&world, "mallory", about_bob()).await;
    assert_eq!(answer, Answer::Refused);
    Ok(())
}

#[tokio::test]
async fn e57_a_relation_replaced_during_the_request_is_answered_once() -> TestResult {
    let world = billing_checks()?
        .retire_relation(20, "file", "viewer")
        .declare(30, "file", "viewer")?
        .write(31, set("file", "x", "viewer"), identity("bob"));
    for (read, expected) in [
        ([10, 10, 40], Answer::Member(Revision(40))),
        ([10, 40, 40], Answer::Member(Revision(40))),
        ([10, 25, 25], Answer::NotMember(Revision(25))),
        ([25, 40, 40], Answer::Refused),
        ([40, 40, 40], Answer::Refused),
    ] {
        let (answer, _) = ask(&heads(&world, read), "billing", about_bob()).await;
        assert_eq!(answer, expected, "{read:?}");
    }
    Ok(())
}

#[tokio::test]
async fn e57_the_event_names_the_relation_to_play_the_filters_check_back() -> TestResult {
    let world = billing_checks()?
        .retire_relation(20, "file", "viewer")
        .declare(30, "file", "viewer")?;
    let (_, event) = ask(&heads(&world, [10, 40, 40]), "billing", about_bob()).await;
    let event = event.ok_or("no event")?;
    let Filtered::Checked { epoch, result } = event.filter else {
        return Err("the filter asked nothing".into());
    };
    let revision = result.as_ref().map_err(ToString::to_string)?.revision;
    assert_eq!((epoch, revision), (Revision(1), Revision(40)));
    let asked = event.request.question.set;
    let (namespace, relation) = (asked.resource.namespace, asked.relation);
    let id = format!("{}/{}@{}", namespace.as_str(), relation.as_str(), epoch.0);
    let rebuilt = Question {
        subject: NamedSubject::Identity(event.request.caller.identity),
        ..question("sungma.check", &id, "checker", "")
    };
    let played_back = world.at(50).closures().probe_at(&rebuilt, revision).await;
    assert_eq!(played_back, result);
    Ok(())
}

#[tokio::test]
async fn e48_nobody_is_a_checker_of_a_relation_that_is_not_live() -> TestResult {
    let world = world()?
        .write(2, checkers("invoice@1"), identity("billing"))
        .write(2, checkers("invoice/payer@1"), identity("billing"))
        .retire_relation(5, "invoice", "payer");
    for name in ["payer", "nothing"] {
        let world = world.at(10);
        let (answer, event) = ask(&world, "billing", question("invoice", "7", name, "bob")).await;
        assert_eq!(answer, Answer::Refused);
        let event = event.ok_or("no event")?;
        assert_eq!(event.filter, Filtered::NotLive(Revision(10)));
        assert_eq!(event.result, None);
        assert!(!world.reads().contains(&"facts"));
    }
    Ok(())
}

#[tokio::test]
async fn a_later_relation_of_the_name_has_none_of_the_earlier_ones_checkers() -> TestResult {
    let world = world()?
        .write(2, checkers("invoice/viewer@1"), identity("billing"))
        .write(2, checkers("invoice@1"), identity("alice"))
        .write(2, excluded("invoice/viewer@1"), identity("alice"))
        .retire_relation(5, "invoice", "viewer")
        .declare(8, "invoice", "viewer")?;
    let asked = || question("invoice", "7", "viewer", "bob");
    let cases = [
        (4, "billing", Answer::NotMember(Revision(4))),
        (4, "alice", Answer::Refused),
        (8, "billing", Answer::Refused),
        (8, "alice", Answer::NotMember(Revision(8))),
    ];
    for (head, caller, expected) in cases {
        let (answer, _) = ask(&world.at(head), caller, asked()).await;
        assert_eq!(answer, expected, "{caller} at {head}");
    }
    Ok(())
}

#[tokio::test]
async fn e47_each_refusal_has_an_event_that_names_the_caller_and_its_question() -> TestResult {
    let world = world()?;
    let events = FakeEvents::default();
    let service = world.serve(events.clone());
    let asked = [
        ("invoice", "viewer"),
        ("invoice", "payer"),
        ("file", "viewer"),
    ]
    .map(|(namespace, relation)| request("billing", question(namespace, "7", relation, "bob")));
    for request in &asked {
        let answered = service.answer(request.clone()).await;
        assert_eq!(answered.answer, Answer::Refused);
    }
    let requests: Vec<_> = events
        .kept()
        .into_iter()
        .map(|event| event.data.request)
        .collect();
    assert_eq!(requests, asked);
    Ok(())
}

#[tokio::test]
async fn e49_an_excluded_caller_is_refused_where_it_is_excluded() -> TestResult {
    let group = set("sungma.group", "ops", "member");
    let world = world()?
        .declare(1, "sungma.group", "member")?
        .resources(&["ops"])
        .write(2, group, identity("billing"))
        .write(2, checkers("invoice@1"), Subject::Subjectset(group));
    let answered = || Answer::NotMember(Revision(10));
    let (of_payer, of_all) = (excluded("invoice/payer@1"), excluded("invoice@1"));
    let cases = [
        (vec![], answered(), answered()),
        (vec![of_payer], answered(), Answer::Refused),
        (
            vec![of_payer, checkers("invoice/payer@1")],
            answered(),
            Answer::Refused,
        ),
        (vec![of_all], Answer::Refused, Answer::Refused),
        (
            vec![of_all, checkers("invoice/viewer@1")],
            answered(),
            Answer::Refused,
        ),
    ];
    for (added, viewer, payer) in cases {
        let world = added.iter().fold(world.clone(), |world, set| {
            world.write(3, *set, identity("billing"))
        });
        for (relation, expected) in [("viewer", viewer), ("payer", payer)] {
            let asked = question("invoice", "7", relation, "bob");
            let (answer, _) = ask(&world, "billing", asked).await;
            assert_eq!(answer, expected, "{relation}: {added:?}");
        }
    }
    Ok(())
}

#[tokio::test]
async fn each_check_reads_the_head_for_itself() -> TestResult {
    let world = billing_checks()?.write(3, set("file", "x", "viewer"), identity("bob"));
    for (caller, asked) in [("billing", 3), ("mallory", 2)] {
        let world = world.at(10);
        ask(&world, caller, about_bob()).await;
        let reads = world.reads();
        assert_eq!(reads.iter().filter(|read| **read == "head").count(), asked);
    }
    Ok(())
}

#[tokio::test]
async fn a_direct_checkers_request_makes_these_store_calls() -> TestResult {
    let world = billing_checks()?.write(3, set("file", "x", "viewer"), identity("bob"));
    let (answer, _) = ask(&world, "billing", about_bob()).await;
    assert_eq!(answer, Answer::Member(Revision(10)));
    let live_relation = ["head", "names", "relation"];
    let checker = [
        "head", "names", "relation", "facts", "relation", "facts", "facts",
    ];
    let question = ["head", "names", "relation", "facts"];
    let calls = [&live_relation[..], &checker, &question].concat();
    assert_eq!(world.reads(), calls);
    Ok(())
}

#[tokio::test]
async fn e53_one_event_holds_both_checks() -> TestResult {
    let viewer = checkers("invoice/viewer@1");
    let world = world()?.write(2, viewer, identity("billing")).write(
        3,
        set("invoice", "7", "viewer"),
        identity("bob"),
    );
    let asked = || question("invoice", "7", "viewer", "bob");
    let member = |grounds| Decision {
        revision: Revision(10),
        verdict: Verdict::Member(grounds),
        reason: None,
    };

    let (answer, event) = ask(&world, "billing", asked()).await;
    assert_eq!(answer, Answer::Member(Revision(10)));
    let event = event.ok_or("no event")?;
    let filter = member(vec![fact(viewer, identity("billing"))]);
    assert_eq!(event.filter, checked(Ok(filter)));
    let invoice = set("invoice", "7", "viewer");
    let result = member(vec![fact(invoice, identity("bob"))]);
    assert_eq!(event.result, Some(Ok(result)));

    let (answer, event) = ask(&world, "mallory", asked()).await;
    assert_eq!(answer, Answer::Refused);
    let event = event.ok_or("no event")?;
    assert_eq!(event.filter, checked(Ok(not_member(10))));
    assert_eq!(event.result, None);
    Ok(())
}

#[tokio::test]
async fn e53_a_head_that_cannot_be_read_is_the_filters_error() -> TestResult {
    let world = billing_checks()?;
    for (met, reason, retry) in [
        (down(), Reason::FailedRead, true),
        (garbled(), Reason::BadData, false),
    ] {
        let unread = error(None, reason);
        let at_the_epoch = Filtered::Unread(unread.clone());
        let at_the_check = checked(Err(unread));
        for (heads, filter) in [
            (vec![Err(met.clone())], at_the_epoch),
            (vec![Ok(Revision(10)), Err(met.clone())], at_the_check),
        ] {
            let world = world.with_heads(heads);
            for caller in ["billing", "mallory"] {
                let (answer, event) = ask(&world, caller, about_bob()).await;
                assert_eq!(answer, Answer::Error { retry });
                let event = event.ok_or("no event")?;
                assert_eq!(event.filter, filter);
                assert_eq!(event.result, None);
            }
        }
    }
    Ok(())
}

#[tokio::test]
async fn a_head_that_only_the_question_cannot_read_is_its_error() -> TestResult {
    let world = billing_checks()?;
    let read = || Ok(Revision(10));
    let world = world.with_heads(vec![read(), read(), Err(down())]);
    let (answer, event) = ask(&world, "billing", about_bob()).await;
    assert_eq!(answer, Answer::Error { retry: true });
    let event = event.ok_or("no event")?;
    assert!(matches!(
        event.filter,
        Filtered::Checked { result: Ok(_), .. }
    ));
    let unread = error(None, Reason::FailedRead);
    assert_eq!(event.result, Some(Err(unread)));
    Ok(())
}

#[tokio::test]
async fn e58_the_callers_floor_reaches_only_its_own_question() -> TestResult {
    let world = billing_checks()?;
    let asked = || Question {
        floor: Some(Revision(11)),
        ..about_bob()
    };
    let (answer, event) = ask(&world, "billing", asked()).await;
    assert_eq!(answer, Answer::Error { retry: true });
    let event = event.ok_or("no event")?;
    assert!(matches!(
        &event.filter,
        Filtered::Checked { result: Ok(filter), .. } if filter.revision == Revision(10)
    ));
    let ahead = error(Some(10), Reason::TokenAhead);
    assert_eq!(event.result, Some(Err(ahead)));

    let (answer, event) = ask(&world, "mallory", asked()).await;
    assert_eq!(answer, Answer::Refused);
    assert_eq!(event.ok_or("no event")?.result, None);

    let caught_up = heads(&world, [10, 10, 11]);
    let (answer, _) = ask(&caught_up, "billing", asked()).await;
    assert_eq!(answer, Answer::NotMember(Revision(11)));
    Ok(())
}

#[tokio::test]
async fn e54_when_the_filter_cannot_tell_the_caller_gets_an_error() -> TestResult {
    let world = world()?.write(3, set("file", "x", "viewer"), identity("bob"));
    for (met, reason, retry) in [
        (down(), Reason::FailedRead, true),
        (garbled(), Reason::BadData, false),
    ] {
        let world = world.at(10).fail_facts(checkers("file/viewer@1"), met);
        let (answer, event) = ask(&world, "mallory", about_bob()).await;
        assert_eq!(answer, Answer::Error { retry });
        let event = event.ok_or("no event")?;
        let unread = error(Some(10), reason);
        assert_eq!(event.filter, checked(Err(unread)));
        assert_eq!(event.result, None);
        let (answer, _) = ask(&world, "mallory", question("file", "x", "none", "bob")).await;
        assert_eq!(answer, Answer::Refused);
    }
    Ok(())
}

#[tokio::test]
async fn e54_a_relation_that_cannot_be_read_is_an_error() -> TestResult {
    let world = billing_checks()?;
    for (met, reason, retry) in [
        (down(), Reason::FailedRead, true),
        (garbled(), Reason::BadData, false),
    ] {
        let mut no_names = world.at(10);
        no_names.table = no_names.table.fail(met.clone());
        let no_relation = world.at(10).fail_relation("file", "viewer", met);
        for world in [no_names, no_relation] {
            let (answer, event) = ask(&world, "billing", about_bob()).await;
            assert_eq!(answer, Answer::Error { retry });
            let event = event.ok_or("no event")?;
            let unread = Filtered::Unread(error(Some(10), reason));
            assert_eq!(event.filter, unread);
            assert_eq!(event.result, None);
            assert!(!world.reads().contains(&"facts"));
        }
    }
    Ok(())
}

#[tokio::test]
async fn a_checker_gets_the_error_of_its_own_question() -> TestResult {
    let world = billing_checks()?;
    for (error, retry) in [(down(), true), (garbled(), false)] {
        let world = world.at(10).fail_facts(set("file", "x", "viewer"), error);
        let (answer, event) = ask(&world, "billing", about_bob()).await;
        assert_eq!(answer, Answer::Error { retry });
        let event = event.ok_or("no event")?;
        assert!(matches!(
            event.filter,
            Filtered::Checked { result: Ok(_), .. }
        ));
        assert!(matches!(event.result, Some(Err(_))));
    }
    Ok(())
}

#[tokio::test]
async fn e52_a_subject_with_no_record_looks_like_any_other_that_is_out() -> TestResult {
    let world = billing_checks()?;
    for subject in ["alice", "nobody"] {
        let (answer, _) = ask(&world, "billing", question("file", "x", "viewer", subject)).await;
        assert_eq!(answer, Answer::NotMember(Revision(10)));
    }
    Ok(())
}
