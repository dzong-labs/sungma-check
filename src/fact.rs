use std::future::Future;

use crate::{NameId, NamespaceId, ReadError, Revision};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ResourceId(pub u64);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct IdentityId(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Resource {
    pub namespace: NamespaceId,
    pub id: ResourceId,
}

impl Resource {
    pub(crate) fn subjectset(&self, relation: NameId) -> Subjectset {
        Subjectset {
            resource: *self,
            relation,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Subjectset {
    pub resource: Resource,
    pub relation: NameId,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Subject {
    Identity(IdentityId),
    Subjectset(Subjectset),
    ResourceMember(Resource),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Fact {
    pub set: Subjectset,
    pub subject: Subject,
}

pub trait FactReader {
    fn subjects(
        &self,
        set: &Subjectset,
    ) -> impl Future<Output = Result<Vec<(Subject, Revision)>, ReadError>> + Send;

    fn subjectsets(
        &self,
        set: &Subjectset,
    ) -> impl Future<Output = Result<Vec<(Subjectset, Revision)>, ReadError>> + Send;

    fn written(
        &self,
        set: &Subjectset,
        subject: &Subject,
    ) -> impl Future<Output = Result<Option<Revision>, ReadError>> + Send;
}
