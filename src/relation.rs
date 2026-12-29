use std::future::Future;

use crate::{Bytecode, ReadError, Revision};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct NamespaceId(pub u32);

/// A relation name, as a number. It names a relation only within a namespace.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct NameId(pub u32);

/// A retired relation and a later one of the same name share this. The epoch
/// tells them apart.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct RelationId {
    pub namespace: NamespaceId,
    pub name: NameId,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Relation {
    pub id: RelationId,
    /// The revision of the version that introduced the relation.
    pub epoch: Revision,
    pub rewrite: Bytecode,
}

/// Relations as they are at the one revision the reader was created at. The
/// `RelationReader` assume-guarantee document says what an implementation
/// owes (RRG1 to RRG9).
pub trait RelationReader {
    /// `None` when no relation with this identifier is live, never because the
    /// reader couldn't tell (RRG1).
    fn relation(
        &self,
        id: RelationId,
    ) -> impl Future<Output = Result<Option<Relation>, ReadError>> + Send;
}
