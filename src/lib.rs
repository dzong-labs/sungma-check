mod closures;
mod evaluate;
mod event;
mod fact;
mod head;
mod name;
mod read;
mod reads;
mod relation;
mod rewrite;
mod solve;
mod term;
#[cfg(feature = "testkit")]
pub mod testkit;

pub use closures::{Closures, ReaderFactory};
pub use evaluate::{DepthLimit, EvaluationError, Verdict, evaluate};
pub use event::{CheckResult, Event, EventId, EventStore, ProcessId, Question, Reason, Recording};
pub use fact::{Fact, FactReader, IdentityId, Resource, ResourceId, Subject, Subjectset};
pub use head::{HeadReader, NoRevision, head_revision};
pub use name::{
    Answers, Asked, Identity, Name, NameReader, NamedResource, NamedSubject, NamedSubjectset,
    ResourceName,
};
pub use read::{ReadError, Revision};
pub use relation::{NameId, NamespaceId, Relation, RelationId, RelationReader};
pub use rewrite::{Bytecode, Exclusion, Operands, Rewrite};

#[must_use]
pub fn version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}

#[cfg(test)]
mod tests {
    #[test]
    fn version_is_the_package_version() {
        assert_eq!(super::version(), env!("CARGO_PKG_VERSION"));
    }
}
