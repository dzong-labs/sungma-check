#![allow(dead_code)]

use proptest::{prelude::Strategy, sample::select};
use sungma_check::{
    Bytecode, IdentityId, NameId, NamespaceId, ReadError, RelationId, Resource, ResourceId,
    Revision, Subject, Subjectset,
    testkit::{Expr, History},
};

pub type TestResult = Result<(), ReadError>;

pub const FILE: NamespaceId = NamespaceId(7);
pub const TEAM: NamespaceId = NamespaceId(8);

pub const VIEWER: NameId = NameId(1);
pub const EDITOR: NameId = NameId(2);
pub const OWNER: NameId = NameId(3);
pub const BANNED: NameId = NameId(4);
pub const MEMBER: NameId = NameId(5);
pub const PARENT: NameId = NameId(6);

pub fn down() -> ReadError {
    ReadError::Failed("down".into())
}

pub fn garbled() -> ReadError {
    ReadError::BadData("garbled".into())
}

pub fn any_error() -> impl Strategy<Value = ReadError> {
    select(vec![down(), garbled()])
}

pub fn computed(name: NameId) -> Expr {
    Expr::Computed(name)
}

pub fn excl(base: Expr, excluded: Expr) -> Expr {
    Expr::Exclusion(Box::new(base), Box::new(excluded))
}

pub fn declare(
    history: History,
    at: u64,
    id: RelationId,
    rewrite: &Expr,
) -> Result<History, ReadError> {
    Ok(history.declare(Revision(at), id, Bytecode::new(rewrite.words())?))
}

pub fn id(namespace: NamespaceId, name: NameId) -> RelationId {
    RelationId { namespace, name }
}

pub fn number(text: &str) -> u64 {
    text.bytes().fold(0xcbf2_9ce4_8422_2325, |hash, byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
    })
}

pub fn identity_number(text: &str) -> u32 {
    text.bytes().fold(0x811c_9dc5, |hash, byte| {
        (hash ^ u32::from(byte)).wrapping_mul(0x0100_0193)
    })
}

pub fn resource(namespace: NamespaceId, id: &str) -> Resource {
    Resource {
        namespace,
        id: ResourceId(number(id)),
    }
}

pub fn set(namespace: NamespaceId, id: &str, relation: NameId) -> Subjectset {
    Subjectset {
        resource: resource(namespace, id),
        relation,
    }
}

pub fn identity(name: &str) -> Subject {
    Subject::Identity(IdentityId(identity_number(name)))
}

pub fn file(relation: NameId) -> Subjectset {
    set(FILE, "x", relation)
}
