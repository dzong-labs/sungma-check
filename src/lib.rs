mod closures;
mod decision;
mod evaluate;
mod fact;
mod head;
mod name;
mod read;
mod reads;
mod reason;
mod relation;
mod rewrite;
mod solve;
mod term;
#[cfg(feature = "testkit")]
pub mod testkit;

pub use closures::{Closures, LiveEpoch, ReaderFactory};
pub use decision::{CheckError, Decision, Question};
pub use evaluate::{DepthLimit, EvaluationError, Verdict, evaluate};
pub use fact::{Fact, FactReader, IdentityId, Resource, ResourceId, Subject, Subjectset};
pub use head::{HeadReader, NoRevision, head_revision};
pub use name::{
    Answers, Asked, Identity, Name, NameReader, NamedResource, NamedSubject, NamedSubjectset,
    ResourceName,
};
pub use read::{ReadError, Revision};
pub use reason::Reason;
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
