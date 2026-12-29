use std::{future::Future, sync::Arc};

use crate::{NameId, NamespaceId, ReadError, Revision};

/// The id part of a resource name. Its text is never parsed.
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

/// A principal outside Sungma. Its text is never parsed, so it may look like a
/// subjectset and still be an identity (FRG5).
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

/// `namespace:id`
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Resource {
    pub namespace: NamespaceId,
    pub id: ResourceId,
}

/// `namespace:id#relation`
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Subjectset {
    pub resource: Resource,
    /// A name in the resource's namespace.
    pub relation: NameId,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Subject {
    Identity(Identity),
    Subjectset(Subjectset),
    /// `namespace:id#...`, the resource itself.
    ResourceMember(Resource),
}

/// The facts stored at the one revision the reader was created at, each with
/// the revision its fact was written at. Stored isn't the same as counting:
/// orphaned facts are given too (FRG4). The `FactReader` assume-guarantee
/// document says what an implementation owes (FRG1 to FRG11).
pub trait FactReader {
    /// Every subject stored under `set`, or an error: never part of the list
    /// (FRG6).
    fn subjects(
        &self,
        set: &Subjectset,
    ) -> impl Future<Output = Result<Vec<(Subject, Revision)>, ReadError>> + Send;

    /// The subjectsets among [`FactReader::subjects`].
    fn subjectsets(
        &self,
        set: &Subjectset,
    ) -> impl Future<Output = Result<Vec<(Subjectset, Revision)>, ReadError>> + Send;

    /// When the fact binding `subject` to `set` was written, `None` when it
    /// isn't stored.
    fn written(
        &self,
        set: &Subjectset,
        subject: &Subject,
    ) -> impl Future<Output = Result<Option<Revision>, ReadError>> + Send;
}
