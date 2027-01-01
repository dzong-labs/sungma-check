use crate::{
    CheckError, Decision, DepthLimit, FactReader, HeadReader, NameReader, NoRevision, Question,
    ReadError, Reason, RelationReader, Revision, Subject, Subjectset, Verdict, evaluate,
    head::choose,
    name::{LookedUp, look_up},
};

pub trait ReaderFactory {
    type Relations: RelationReader + Send + Sync;
    type Facts: FactReader + Send + Sync;

    fn readers(&self, revision: Revision) -> (Self::Relations, Self::Facts);
}

pub struct Closures<H, N, F> {
    head: H,
    names: N,
    factory: F,
    limit: DepthLimit,
}

fn unread(revision: Option<Revision>, error: &ReadError) -> CheckError {
    CheckError {
        revision,
        reasons: vec![error.reason()],
    }
}

fn no_revision(none: &NoRevision) -> CheckError {
    match none {
        NoRevision::FloorAhead { head } => CheckError {
            revision: Some(*head),
            reasons: vec![Reason::TokenAhead],
        },
        NoRevision::HeadUnread(error) => unread(None, error),
    }
}

impl<H, N, F> Closures<H, N, F>
where
    H: HeadReader + Sync,
    N: NameReader + Sync,
    F: ReaderFactory + Sync,
{
    pub fn new(head: H, names: N, factory: F, limit: DepthLimit) -> Self {
        Self {
            head,
            names,
            factory,
            limit,
        }
    }

    pub async fn probe(&self, question: &Question) -> Result<Decision, CheckError> {
        let head = self.head.head().await;
        self.probe_at(head, question).await
    }

    pub async fn probe_at(
        &self,
        head: Result<Revision, ReadError>,
        question: &Question,
    ) -> Result<Decision, CheckError> {
        let revision = choose(head, question.floor).map_err(|none| no_revision(&none))?;
        let looked_up = look_up(&self.names, &question.set, &question.subject)
            .await
            .map_err(|error| unread(Some(revision), &error))?;
        let (verdict, reason) = match looked_up {
            LookedUp::Ids(set, subject) => (self.probe_ids(&set, &subject, revision).await?, None),
            LookedUp::NotDefined => (Verdict::NotMember, Some(Reason::NotDefined)),
            LookedUp::Unused => (Verdict::NotMember, None),
        };
        Ok(Decision {
            revision,
            verdict,
            reason,
        })
    }

    async fn probe_ids(
        &self,
        set: &Subjectset,
        subject: &Subject,
        revision: Revision,
    ) -> Result<Verdict, CheckError> {
        let (relations, facts) = self.factory.readers(revision);
        evaluate(&relations, &facts, set, subject, self.limit)
            .await
            .map_err(|met| CheckError {
                revision: Some(revision),
                reasons: met.reasons(),
            })
    }
}
