use crate::{
    CheckError, Decision, DepthLimit, FactReader, HeadReader, Name, NameReader, NoRevision,
    Question, ReadError, Reason, RelationReader, Revision, Subject, Subjectset, Verdict, evaluate,
    head_revision,
    name::{LookedUp, look_up, look_up_relation},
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

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LiveEpoch {
    pub revision: Revision,
    pub epoch: Option<Revision>,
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

    async fn revision(&self, floor: Option<Revision>) -> Result<Revision, CheckError> {
        head_revision(&self.head, floor)
            .await
            .map_err(|none| no_revision(&none))
    }

    pub async fn epoch(&self, namespace: &Name, relation: &Name) -> Result<LiveEpoch, CheckError> {
        let revision = self.revision(None).await?;
        let epoch = self
            .live_epoch(namespace, relation, revision)
            .await
            .map_err(|error| unread(Some(revision), &error))?;
        Ok(LiveEpoch { revision, epoch })
    }

    async fn live_epoch(
        &self,
        namespace: &Name,
        relation: &Name,
        revision: Revision,
    ) -> Result<Option<Revision>, ReadError> {
        let Some(id) = look_up_relation(&self.names, namespace, relation).await? else {
            return Ok(None);
        };
        let (relations, _) = self.factory.readers(revision);
        let relation = relations.relation(id).await?;
        Ok(relation.map(|live| live.epoch))
    }

    pub async fn probe(&self, question: &Question) -> Result<Decision, CheckError> {
        let revision = self.revision(question.floor).await?;
        self.probe_at(question, revision).await
    }

    pub async fn probe_at(
        &self,
        question: &Question,
        revision: Revision,
    ) -> Result<Decision, CheckError> {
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
