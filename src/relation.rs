use std::future::Future;

use crate::{Bytecode, ReadError, Revision};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct NamespaceId(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct NameId(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct RelationId {
    pub namespace: NamespaceId,
    pub name: NameId,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Relation {
    pub id: RelationId,
    pub epoch: Revision,
    pub rewrite: Bytecode,
}

pub trait RelationReader {
    fn relation(
        &self,
        id: RelationId,
    ) -> impl Future<Output = Result<Option<Relation>, ReadError>> + Send;
}
