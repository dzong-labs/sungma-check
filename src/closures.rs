use std::sync::atomic::{AtomicU64, Ordering};

use crate::{
    CheckResult, DepthLimit, EvaluationError, Event, EventId, EventStore, Fact, FactReader,
    HeadReader, Identity, NoRevision, ProcessId, Question, ReadError, Reason, Recording,
    RelationReader, Revision, Verdict, evaluate, head_revision,
};

pub trait ReaderFactory {
    type Relations: RelationReader + Send + Sync;
    type Facts: FactReader + Send + Sync;

    fn readers(&self, revision: Revision) -> (Self::Relations, Self::Facts);
}

pub struct Closures<H, F, E, I> {
    process: ProcessId,
    head: H,
    factory: F,
    events: E,
    ids: I,
    limit: DepthLimit,
    next_number: AtomicU64,
}

struct Finding {
    result: CheckResult,
    grounds: Vec<Fact>,
    reasons: Vec<Reason>,
}

impl Finding {
    fn without_grounds(result: CheckResult, reasons: Vec<Reason>) -> Self {
        Self {
            result,
            grounds: Vec::new(),
            reasons,
        }
    }
}

fn causes(met: EvaluationError) -> Vec<Reason> {
    if met.contradictory() {
        return vec![Reason::Contradictory];
    }
    let EvaluationError {
        failed_read,
        bad_data,
        limit_passed,
    } = met;
    [
        (failed_read, Reason::FailedRead),
        (bad_data, Reason::BadData),
        (limit_passed, Reason::Limit),
    ]
    .into_iter()
    .filter_map(|(held, reason)| held.then_some(reason))
    .collect()
}

fn unread(none: NoRevision) -> (Option<Revision>, Finding) {
    let result = CheckResult::Error {
        retry: none.retry(),
    };
    let (head, reason) = match none {
        NoRevision::FloorAhead { head } => (Some(head), Reason::TokenAhead),
        NoRevision::HeadUnread(ReadError::Failed(_)) => (None, Reason::FailedRead),
        NoRevision::HeadUnread(ReadError::BadData(_)) => (None, Reason::BadData),
    };
    (head, Finding::without_grounds(result, vec![reason]))
}

impl<H, F, E, I> Closures<H, F, E, I>
where
    H: HeadReader + Sync,
    F: ReaderFactory + Sync,
    E: EventStore + Sync,
    I: Fn() -> EventId + Sync,
{
    pub fn new(
        process: ProcessId,
        head: H,
        factory: F,
        events: E,
        ids: I,
        limit: DepthLimit,
    ) -> Self {
        Self {
            process,
            head,
            factory,
            events,
            ids,
            limit,
            next_number: AtomicU64::new(0),
        }
    }

    pub async fn probe(&self, caller: Identity, question: Question) -> CheckResult {
        let (revision, found) = match head_revision(&self.head, question.floor).await {
            Ok(revision) => (Some(revision), self.find(&question, revision).await),
            Err(none) => unread(none),
        };
        let result = found.result;
        let event = Event {
            id: (self.ids)(),
            process: self.process,
            number: self.next_number.fetch_add(1, Ordering::Relaxed),
            caller,
            question,
            result,
            revision,
            grounds: found.grounds,
            reasons: found.reasons,
        };
        match self.events.record(event).await {
            Recording::Acknowledged => result,
            Recording::Failed => CheckResult::Error { retry: true },
        }
    }

    async fn find(&self, question: &Question, revision: Revision) -> Finding {
        let (relations, facts) = self.factory.readers(revision);
        let Question { set, subject, .. } = question;
        match evaluate(&relations, &facts, set, subject, self.limit).await {
            Ok(Verdict::Member(grounds)) => Finding {
                result: CheckResult::Member(revision),
                grounds,
                reasons: Vec::new(),
            },
            Ok(Verdict::NotMember) => {
                Finding::without_grounds(CheckResult::NotMember(revision), Vec::new())
            }
            Err(met) => {
                let result = CheckResult::Error { retry: met.retry() };
                Finding::without_grounds(result, causes(met))
            }
        }
    }
}
