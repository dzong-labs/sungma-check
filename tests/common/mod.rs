use std::{
    pin::pin,
    task::{Context, Poll, Waker},
};

use sungma_check::{
    Identity, NameId, NamespaceId, ReadError, RelationId, Resource, ResourceId, Subject, Subjectset,
};

pub type TestResult = Result<(), ReadError>;

pub const FILE: NamespaceId = NamespaceId(1);
pub const TEAM: NamespaceId = NamespaceId(2);

pub const VIEWER: NameId = NameId(1);
pub const EDITOR: NameId = NameId(2);
pub const OWNER: NameId = NameId(3);
pub const BANNED: NameId = NameId(4);
pub const MEMBER: NameId = NameId(5);
pub const PARENT: NameId = NameId(6);

pub fn block_on<T>(future: impl Future<Output = T>) -> T {
    let mut future = pin!(future);
    let mut context = Context::from_waker(Waker::noop());
    loop {
        if let Poll::Ready(output) = future.as_mut().poll(&mut context) {
            return output;
        }
    }
}

pub fn down() -> ReadError {
    ReadError::Failed("down".into())
}

pub fn id(namespace: NamespaceId, name: NameId) -> RelationId {
    RelationId { namespace, name }
}

pub fn resource(namespace: NamespaceId, id: &str) -> Resource {
    Resource {
        namespace,
        id: ResourceId::new(id),
    }
}

pub fn set(namespace: NamespaceId, id: &str, relation: NameId) -> Subjectset {
    Subjectset {
        resource: resource(namespace, id),
        relation,
    }
}

pub fn identity(name: &str) -> Subject {
    Subject::Identity(Identity::new(name))
}
