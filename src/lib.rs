mod endpoint;
mod evaluate;
mod event;
mod fact;
mod head;
mod read;
mod reads;
mod relation;
mod rewrite;
mod solve;
mod term;
#[cfg(feature = "testkit")]
pub mod testkit;

pub use endpoint::{Endpoint, ReaderFactory};
pub use evaluate::{DepthLimit, EvaluationError, Verdict, evaluate};
pub use event::{Event, EventId, EventStore, ProcessId, Question, Reason, Recording, Reply};
pub use fact::{Fact, FactReader, Identity, Resource, ResourceId, Subject, Subjectset};
pub use head::{HeadReader, NoRevision, head_revision};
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
