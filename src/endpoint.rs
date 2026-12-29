use std::sync::atomic::{AtomicU64, Ordering};

use crate::{
    DepthLimit, EvaluationError, Event, EventId, EventStore, Fact, FactReader, HeadReader,
    Identity, NoRevision, ProcessId, Question, ReadError, Reason, Recording, Relation, RelationId,
    RelationReader, Reply, Revision, Subject, Subjectset, Verdict, evaluate::evaluate_noting,
    head_revision, reads::relation_of,
};

pub trait ReaderFactory {
    type Relations: RelationReader + Send + Sync;
    type Facts: FactReader + Send + Sync;

    fn readers(&self, revision: Revision) -> (Self::Relations, Self::Facts);
}

pub struct Endpoint<H, F, S, E, I> {
    process: ProcessId,
    head: H,
    factory: F,
    readers_of: S,
    events: E,
    ids: I,
    limit: DepthLimit,
    next_number: AtomicU64,
}

struct Finding {
    answer: Reply,
    grounds: Vec<Fact>,
    reasons: Vec<Reason>,
}

impl Finding {
    fn without_grounds(answer: Reply, reasons: Vec<Reason>) -> Self {
        Self {
            answer,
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
    let answer = Reply::Error {
        retry: none.retry(),
    };
    let (head, reason) = match none {
        NoRevision::FloorAhead { head } => (Some(head), Reason::TokenAhead),
        NoRevision::HeadUnread(error) => (None, read_reason(&error)),
    };
    (head, Finding::without_grounds(answer, vec![reason]))
}

impl<H, F, S, E, I> Endpoint<H, F, S, E, I>
where
    H: HeadReader + Sync,
    F: ReaderFactory + Sync,
    S: Fn(RelationId, Revision) -> Subjectset + Sync,
    E: EventStore + Sync,
    I: Fn() -> EventId + Sync,
{
    pub fn new(
        process: ProcessId,
        head: H,
        factory: F,
        readers_of: S,
        events: E,
        ids: I,
        limit: DepthLimit,
    ) -> Self {
        Self {
            process,
            head,
            factory,
            readers_of,
            events,
            ids,
            limit,
            next_number: AtomicU64::new(0),
        }
    }

    pub async fn serve(&self, caller: Identity, question: Question) -> Reply {
        let (revision, found) = match head_revision(&self.head, question.floor).await {
            Ok(revision) => {
                let found = self.check(&caller, &question, revision).await;
                (Some(revision), found)
            }
            Err(none) => unread(none),
        };
        let answer = found.answer;
        let event = Event {
            id: (self.ids)(),
            process: self.process,
            number: self.next_number.fetch_add(1, Ordering::Relaxed),
            caller,
            question,
            answer,
            revision,
            grounds: found.grounds,
            reasons: found.reasons,
        };
        match self.events.record(event).await {
            Recording::Acknowledged => answer,
            Recording::Failed if answer == Reply::Refused => Reply::Refused,
            Recording::Failed => Reply::Error { retry: true },
        }
    }

    async fn check(&self, caller: &Identity, question: &Question, revision: Revision) -> Finding {
        let (relations, facts) = self.factory.readers(revision);
        let admitted = self.admit(&relations, &facts, caller, &question.set).await;
        let (first, live) = match admitted {
            Ok(admitted) => admitted,
            Err(why) => return Finding::without_grounds(Reply::Refused, why),
        };
        let Question { set, subject, .. } = question;
        let (verdict, met) =
            evaluate_noting(&relations, &facts, set, Some(live), subject, self.limit).await;
        match verdict {
            Some(Verdict::Member(grounds)) => Finding {
                answer: Reply::Member(revision),
                grounds,
                reasons: Vec::new(),
            },
            Some(Verdict::NotMember) => {
                Finding::without_grounds(Reply::NotMember(revision), Vec::new())
            }
            None => {
                let met = first.both(met);
                let answer = Reply::Error { retry: met.retry() };
                Finding::without_grounds(answer, causes(met))
            }
        }
    }

    async fn admit(
        &self,
        relations: &F::Relations,
        facts: &F::Facts,
        caller: &Identity,
        set: &Subjectset,
    ) -> Result<(EvaluationError, Relation), Vec<Reason>> {
        let id = relation_of(set);
        let live = match relations.relation(id).await {
            Ok(Some(live)) => live,
            Ok(None) => return Err(vec![Reason::NotReader]),
            Err(error) => return Err(vec![read_reason(&error)]),
        };
        let readers = (self.readers_of)(id, live.epoch);
        let caller = Subject::Identity(caller.clone());
        let asked = evaluate_noting(relations, facts, &readers, None, &caller, self.limit).await;
        match asked {
            (Some(Verdict::Member(_)), met) => Ok((met, live)),
            (Some(Verdict::NotMember), _) => Err(vec![Reason::NotReader]),
            (None, met) => Err(causes(met)),
        }
    }
}
