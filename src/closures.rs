use std::sync::atomic::{AtomicU64, Ordering};

use crate::{
    CheckResult, DepthLimit, EvaluationError, Event, EventId, EventStore, Fact, FactReader,
    HeadReader, Identity, NameReader, NoRevision, ProcessId, Question, ReadError, Reason,
    Recording, RelationReader, Revision, Subject, Subjectset, Verdict, evaluate,
    head::choose,
    name::{LookedUp, look_up},
};

pub trait ReaderFactory {
    type Relations: RelationReader + Send + Sync;
    type Facts: FactReader + Send + Sync;

    fn readers(&self, revision: Revision) -> (Self::Relations, Self::Facts);
}

pub struct Closures<H, N, F, E, I> {
    process: ProcessId,
    head: H,
    names: N,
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

fn read_reason(error: &ReadError) -> Reason {
    match error {
        ReadError::Failed(_) => Reason::FailedRead,
        ReadError::BadData(_) => Reason::BadData,
    }
}

fn unread(none: NoRevision) -> (Option<Revision>, Finding) {
    let result = CheckResult::Error {
        retry: none.retry(),
    };
    let (head, reason) = match none {
        NoRevision::FloorAhead { head } => (Some(head), Reason::TokenAhead),
        NoRevision::HeadUnread(error) => (None, read_reason(&error)),
    };
    (head, Finding::without_grounds(result, vec![reason]))
}

impl<H, N, F, E, I> Closures<H, N, F, E, I>
where
    H: HeadReader + Sync,
    N: NameReader + Sync,
    F: ReaderFactory + Sync,
    E: EventStore + Sync,
    I: Fn() -> EventId + Sync,
{
    pub fn new(
        process: ProcessId,
        head: H,
        names: N,
        factory: F,
        events: E,
        ids: I,
        limit: DepthLimit,
    ) -> Self {
        Self {
            process,
            head,
            names,
            factory,
            events,
            ids,
            limit,
            next_number: AtomicU64::new(0),
        }
    }

    pub async fn probe(&self, caller: Identity, question: Question) -> CheckResult {
        let head = self.head.head().await;
        self.probe_at(head, caller, question).await
    }

    pub async fn probe_at(
        &self,
        head: Result<Revision, ReadError>,
        caller: Identity,
        question: Question,
    ) -> CheckResult {
        let (revision, found) = match choose(head, question.floor) {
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
        match look_up(&self.names, &question.set, &question.subject).await {
            Ok(LookedUp::Ids(set, subject)) => self.probe_ids(&set, &subject, revision).await,
            Ok(LookedUp::NotDefined) => {
                Finding::without_grounds(CheckResult::NotMember(revision), vec![Reason::NotDefined])
            }
            Ok(LookedUp::Unused) => {
                Finding::without_grounds(CheckResult::NotMember(revision), Vec::new())
            }
            Err(error) => {
                let result = CheckResult::Error {
                    retry: error.retry(),
                };
                Finding::without_grounds(result, vec![read_reason(&error)])
            }
        }
    }

    async fn probe_ids(&self, set: &Subjectset, subject: &Subject, revision: Revision) -> Finding {
        let (relations, facts) = self.factory.readers(revision);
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
