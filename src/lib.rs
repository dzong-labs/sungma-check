mod fact;
mod read;
mod relation;
mod rewrite;
#[cfg(feature = "testkit")]
pub mod testkit;

pub use fact::{FactReader, Identity, Resource, ResourceId, Subject, Subjectset};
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
