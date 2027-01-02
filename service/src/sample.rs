use sungma_check::{
    Answers, Asked, Bytecode, Fact, HeadReader, IdentityId, NameId, NameReader, NamespaceId,
    ReadError, ReaderFactory, RelationId, Resource, ResourceId, Revision, Subject, Subjectset,
    testkit::{Expr, History, MemoryNames, MemoryReader, hash},
};

use crate::Store;

const HEAD: Revision = Revision(10);

#[must_use]
pub fn resource(namespace: &str, id: &str) -> Resource {
    Resource {
        namespace: NamespaceId(hash(namespace)),
        id: ResourceId(u64::from(hash(id))),
    }
}

#[must_use]
pub fn set(namespace: &str, id: &str, relation: &str) -> Subjectset {
    Subjectset {
        resource: resource(namespace, id),
        relation: NameId(hash(relation)),
    }
}

#[must_use]
pub fn identity(name: &str) -> Subject {
    Subject::Identity(IdentityId(hash(name)))
}

#[must_use]
pub fn fact(set: Subjectset, subject: Subject) -> Fact {
    Fact { set, subject }
}

#[must_use]
pub fn checkers(resource: &str) -> Subjectset {
    set("sungma.check", resource, "checker")
}

#[must_use]
pub fn relation_id(namespace: &str, relation: &str) -> RelationId {
    RelationId {
        namespace: NamespaceId(hash(namespace)),
        name: NameId(hash(relation)),
    }
}

#[derive(Clone)]
pub struct Model {
    pub table: MemoryNames,
    pub history: History,
}

impl Model {
    pub fn new() -> Result<Self, ReadError> {
        let of_parent = Expr::FactTo {
            factset: NameId(hash("parent")),
            name: NameId(hash("checker")),
        };
        let checker = Expr::Exclusion(
            Box::new(Expr::Union(vec![Expr::This, of_parent])),
            Box::new(Expr::Computed(NameId(hash("excluded")))),
        );
        let model = Self {
            table: MemoryNames::default(),
            history: History::default(),
        };
        model
            .names(&["sungma.check", "checker", "excluded", "parent"])
            .declare_as(1, "sungma.check", "parent", &Expr::This)?
            .declare_as(1, "sungma.check", "excluded", &Expr::This)?
            .declare_as(1, "sungma.check", "checker", &checker)
    }

    #[must_use]
    pub fn names(mut self, names: &[&str]) -> Self {
        for name in names {
            self.table = self.table.record(name, NameId(hash(name)));
        }
        self
    }

    #[must_use]
    pub fn resources(mut self, resources: &[&str]) -> Self {
        for id in resources {
            self.table = self
                .table
                .record_resource(id, ResourceId(u64::from(hash(id))));
        }
        self
    }

    #[must_use]
    pub fn identities(mut self, identities: &[&str]) -> Self {
        for name in identities {
            self.table = self.table.record_identity(name, IdentityId(hash(name)));
        }
        self
    }

    pub fn declare_as(
        mut self,
        at: u64,
        namespace: &str,
        relation: &str,
        rewrite: &Expr,
    ) -> Result<Self, ReadError> {
        let id = relation_id(namespace, relation);
        let rewrite = Bytecode::new(rewrite.words())?;
        self.history = self.history.declare(Revision(at), id, rewrite);
        Ok(self)
    }

    pub fn declare(self, at: u64, namespace: &str, relation: &str) -> Result<Self, ReadError> {
        let of_relation = format!("{namespace}/{relation}@{at}");
        let of_namespace = format!("{namespace}@1");
        let parent = set("sungma.check", &of_relation, "parent");
        let up = Subject::ResourceMember(resource("sungma.check", &of_namespace));
        Ok(self
            .names(&[namespace, relation])
            .resources(&[&of_relation, &of_namespace])
            .declare_as(at, namespace, relation, &Expr::This)?
            .write(at, parent, up))
    }

    #[must_use]
    pub fn write(mut self, at: u64, set: Subjectset, subject: Subject) -> Self {
        self.history = self.history.write(Revision(at), &set, &subject);
        self
    }
}

fn model() -> Result<Model, ReadError> {
    Ok(Model::new()?
        .declare(1, "file", "viewer")?
        .resources(&["x"])
        .identities(&["billing", "bob"])
        .write(2, checkers("file/viewer@1"), identity("billing"))
        .write(3, set("file", "x", "viewer"), identity("bob")))
}

#[derive(Clone, Copy)]
pub struct Head;

impl HeadReader for Head {
    async fn head(&self) -> Result<Revision, ReadError> {
        Ok(HEAD)
    }
}

pub struct Names;

impl NameReader for Names {
    async fn ids(&self, asked: &Asked) -> Result<Answers, ReadError> {
        model()?.table.ids(asked).await
    }
}

pub struct Readers(History);

impl ReaderFactory for Readers {
    type Relations = MemoryReader;
    type Facts = MemoryReader;

    fn readers(&self, revision: Revision) -> (MemoryReader, MemoryReader) {
        let reader = MemoryReader::new(&self.0, revision);
        (reader.clone(), reader)
    }
}

pub fn store() -> Result<Store<Head, Names, Readers>, ReadError> {
    Ok(Store {
        head: Head,
        names: Names,
        factory: Readers(model()?.history),
    })
}
