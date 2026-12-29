//! Sungma's Check service: answers whether a subject holds a relation on an object

mod fact;
mod read;
mod relation;
#[cfg(feature = "testkit")]
pub mod testkit;

pub use fact::{FactReader, Identity, Resource, ResourceId, Subject, Subjectset};
pub use read::{ReadError, Revision};
pub use relation::{Bytecode, NameId, NamespaceId, Relation, RelationId, RelationReader};

/// The crate's version, as Cargo.toml sets it.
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
