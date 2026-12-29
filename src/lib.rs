mod choose;
mod evaluate;
mod fact;
mod read;
mod reads;
mod relation;
mod rewrite;
mod solve;
mod term;
#[cfg(feature = "testkit")]
pub mod testkit;

pub use choose::{LatestReader, NoRevision, RevisionChooser, Timer};
pub use evaluate::{DepthLimit, EvaluationError, Verdict, evaluate};
pub use fact::{Fact, FactReader, Identity, Resource, ResourceId, Subject, Subjectset};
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
