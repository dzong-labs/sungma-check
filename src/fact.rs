use std::{future::Future, sync::Arc};

use crate::{NameId, NamespaceId, ReadError, Revision};

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ResourceId(Arc<str>);

impl ResourceId {
    pub fn new(id: impl Into<Arc<str>>) -> Self {
        Self(id.into())
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Identity(Arc<str>);

impl Identity {
    pub fn new(identity: impl Into<Arc<str>>) -> Self {
        Self(identity.into())
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Resource {
    pub namespace: NamespaceId,
    pub id: ResourceId,
}

impl Resource {
    pub(crate) fn subjectset(&self, relation: NameId) -> Subjectset {
        Subjectset {
            resource: self.clone(),
            relation,
        }
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Subjectset {
    pub resource: Resource,
    pub relation: NameId,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Subject {
    Identity(Identity),
    Subjectset(Subjectset),
    ResourceMember(Resource),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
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
