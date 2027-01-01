mod common;

use common::{
    FakeEvents, TestResult, World, checkers, excluded, fact, identity, not_member, question,
    request, set, world,
};
use sungma_check::{
    CheckError, Decision, Question, Reason, Revision, Subject, Verdict,
    testkit::{down, garbled},
};
use sungma_check_service::{Answer, Filtered, RequestRecord, Unasked};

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
    for other in [
        question("invoice", "7", "payer", "bob"),
        question("file", "x", "viewer", "bob"),
    ] {
        let (answer, event) = ask(&world, "billing", other).await;
        assert_eq!(answer, Answer::Refused);
        let event = event.ok_or("no event")?;
        assert_eq!(event.filter, Some(Filtered::Checked(Ok(not_member(10)))));
        assert_eq!(event.result, None);
    }
    Ok(())
}

#[tokio::test]
async fn e31_no_verdict_after_the_caller_stopped_being_a_checker() -> TestResult {
    let viewer = checkers("file/viewer@1");
    let world = world()?
        .write(2, viewer, identity("mallory"))
        .retire(101, viewer, identity("mallory"))
        .write(102, set("file", "x", "viewer"), identity("bob"));
    let asked = || question("file", "x", "viewer", "bob");
    let (before, _) = ask(&world.at(100), "mallory", asked()).await;
    assert_eq!(before, Answer::NotMember(Revision(100)));
    for head in [101, 102] {
        let floored = Question {
            floor: Some(Revision(100)),
            ..asked()
        };
        let (after, _) = ask(&world.at(head), "mallory", floored).await;
        assert_eq!(after, Answer::Refused);
    }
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
        let unasked = Filtered::Unasked(Unasked::NotLive(Revision(10)));
        assert_eq!(event.filter, Some(unasked));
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
    let cases = [
        ("invoice/payer@1", Answer::NotMember(Revision(10))),
        ("invoice@1", Answer::Refused),
        ("sungma", Answer::Refused),
    ];
    for (named_for, viewer) in cases {
        let world = world
            .clone()
            .write(3, excluded(named_for), identity("billing"));
        let (answer, _) = ask(&world, "billing", question("invoice", "7", "viewer", "bob")).await;
        assert_eq!(answer, viewer, "{named_for}");
        let (answer, _) = ask(&world, "billing", question("invoice", "7", "payer", "bob")).await;
        assert_eq!(answer, Answer::Refused, "{named_for}");
    }
    Ok(())
}

#[tokio::test]
async fn e50_one_read_of_the_head_serves_both_checks() -> TestResult {
    let world = world()?
        .write(2, checkers("file/viewer@1"), identity("billing"))
        .write(3, set("file", "x", "viewer"), identity("bob"));
    let (answer, event) = ask(&world, "billing", question("file", "x", "viewer", "bob")).await;
    assert_eq!(answer, Answer::Member(Revision(10)));
    let event = event.ok_or("no event")?;
    assert!(matches!(
        (&event.filter, &event.result),
        (Some(Filtered::Checked(Ok(filter))), Some(Ok(result)))
            if filter.revision == Revision(10) && result.revision == Revision(10)
    ));
    let reads = world.reads();
    assert_eq!(reads.iter().filter(|read| **read == "head").count(), 1);
    assert_eq!(reads.first(), Some(&"head"));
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
    assert_eq!(event.filter, Some(Filtered::Checked(Ok(filter))));
    let invoice = set("invoice", "7", "viewer");
    let result = member(vec![fact(invoice, identity("bob"))]);
    assert_eq!(event.result, Some(Ok(result)));

    let (answer, event) = ask(&world, "mallory", asked()).await;
    assert_eq!(answer, Answer::Refused);
    let event = event.ok_or("no event")?;
    assert_eq!(event.filter, Some(Filtered::Checked(Ok(not_member(10)))));
    assert_eq!(event.result, None);
    Ok(())
}

#[tokio::test]
async fn with_no_revision_the_event_has_only_the_questions_error() -> TestResult {
    let world = world()?.write(2, checkers("file/viewer@1"), identity("billing"));
    let cases = [
        (Err(down()), None, Reason::FailedRead, true),
        (Err(garbled()), None, Reason::BadData, false),
        (
            Ok(Revision(10)),
            Some(Revision(10)),
            Reason::TokenAhead,
            true,
        ),
    ];
    for (head, revision, reason, retry) in cases {
        let world = world.with_head(head);
        for caller in ["billing", "mallory"] {
            let asked = Question {
                floor: Some(Revision(11)),
                ..question("file", "x", "viewer", "bob")
            };
            let (answer, event) = ask(&world, caller, asked).await;
            assert_eq!(answer, Answer::Error { retry });
            let event = event.ok_or("no event")?;
            assert_eq!(event.filter, None);
            let error = CheckError {
                revision,
                reasons: vec![reason],
            };
            assert_eq!(event.result, Some(Err(error)));
        }
        assert_eq!(world.reads(), ["head", "head"]);
    }
    Ok(())
}

#[tokio::test]
async fn e54_when_the_filter_cannot_tell_the_caller_gets_an_error() -> TestResult {
    let world = world()?.write(3, set("file", "x", "viewer"), identity("bob"));
    for (error, reason, retry) in [
        (down(), Reason::FailedRead, true),
        (garbled(), Reason::BadData, false),
    ] {
        let world = world.at(10).fail_facts(checkers("file/viewer@1"), error);
        let (answer, event) = ask(&world, "mallory", question("file", "x", "viewer", "bob")).await;
        assert_eq!(answer, Answer::Error { retry });
        let event = event.ok_or("no event")?;
        let met = CheckError {
            revision: Some(Revision(10)),
            reasons: vec![reason],
        };
        assert_eq!(event.filter, Some(Filtered::Checked(Err(met))));
        assert_eq!(event.result, None);
        let (answer, _) = ask(&world, "mallory", question("file", "x", "none", "bob")).await;
        assert_eq!(answer, Answer::Refused);
    }
    Ok(())
}

#[tokio::test]
async fn e54_a_relation_that_cannot_be_read_is_an_error() -> TestResult {
    let world = world()?.write(2, checkers("file/viewer@1"), identity("billing"));
    for (error, reason, retry) in [
        (down(), Reason::FailedRead, true),
        (garbled(), Reason::BadData, false),
    ] {
        let mut no_names = world.at(10);
        no_names.table = no_names.table.fail(error.clone());
        let no_relation = world.at(10).fail_relation("file", "viewer", error);
        for world in [no_names, no_relation] {
            let asked = question("file", "x", "viewer", "bob");
            let (answer, event) = ask(&world, "billing", asked).await;
            assert_eq!(answer, Answer::Error { retry });
            let event = event.ok_or("no event")?;
            let met = CheckError {
                revision: Some(Revision(10)),
                reasons: vec![reason],
            };
            let unread = Filtered::Unasked(Unasked::Unread(met));
            assert_eq!(event.filter, Some(unread));
            assert_eq!(event.result, None);
            assert!(!world.reads().contains(&"facts"));
        }
    }
    Ok(())
}

#[tokio::test]
async fn a_checker_gets_the_error_of_its_own_question() -> TestResult {
    let world = world()?.write(2, checkers("file/viewer@1"), identity("billing"));
    for (error, retry) in [(down(), true), (garbled(), false)] {
        let world = world.at(10).fail_facts(set("file", "x", "viewer"), error);
        let (answer, event) = ask(&world, "billing", question("file", "x", "viewer", "bob")).await;
        assert_eq!(answer, Answer::Error { retry });
        let event = event.ok_or("no event")?;
        assert!(matches!(event.filter, Some(Filtered::Checked(Ok(_)))));
        assert!(matches!(event.result, Some(Err(_))));
    }
    Ok(())
}

#[tokio::test]
async fn e52_a_subject_with_no_record_looks_like_any_other_that_is_out() -> TestResult {
    let world = world()?.write(2, checkers("file/viewer@1"), identity("billing"));
    for subject in ["alice", "nobody"] {
        let (answer, _) = ask(&world, "billing", question("file", "x", "viewer", subject)).await;
        assert_eq!(answer, Answer::NotMember(Revision(10)));
    }
    Ok(())
}
