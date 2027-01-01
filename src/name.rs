use std::{collections::HashMap, future::Future, hash::Hash, sync::Arc};

use crate::{
    IdentityId, NameId, NamespaceId, ReadError, RelationId, Resource, ResourceId, Subject,
    Subjectset,
};

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Name(Arc<str>);

impl Name {
    pub fn new(name: impl Into<Arc<str>>) -> Self {
        Self(name.into())
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ResourceName(Arc<str>);

impl ResourceName {
    pub fn new(id: impl Into<Arc<str>>) -> Self {
        Self(id.into())
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Identity(Arc<str>);

impl Identity {
    pub fn new(identity: impl Into<Arc<str>>) -> Self {
        Self(identity.into())
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct NamedResource {
    pub namespace: Name,
    pub id: ResourceName,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct NamedSubjectset {
    pub resource: NamedResource,
    pub relation: Name,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum NamedSubject {
    Identity(Identity),
    Subjectset(NamedSubjectset),
    ResourceMember(NamedResource),
}

#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Asked {
    pub names: Vec<Name>,
    pub resources: Vec<ResourceName>,
    pub identities: Vec<Identity>,
}

#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Answers {
    pub names: HashMap<Name, Option<NameId>>,
    pub resources: HashMap<ResourceName, Option<ResourceId>>,
    pub identities: HashMap<Identity, Option<IdentityId>>,
}

pub trait NameReader {
    fn ids(&self, asked: &Asked) -> impl Future<Output = Result<Answers, ReadError>> + Send;
}

pub(crate) enum LookedUp {
    Ids(Subjectset, Subject),
    NotDefined,
    Unused,
}

struct Ids {
    names: HashMap<Name, NameId>,
    resources: HashMap<ResourceName, ResourceId>,
    identities: HashMap<Identity, IdentityId>,
}

pub(crate) async fn look_up<N: NameReader + Sync>(
    reader: &N,
    set: &NamedSubjectset,
    subject: &NamedSubject,
) -> Result<LookedUp, ReadError> {
    let asked = Asked::about(set, subject);
    let answers = reader.ids(&asked).await?;
    let ids = Ids {
        names: found("name", &asked.names, &answers.names, Name::as_str)?,
        resources: found(
            "resource id",
            &asked.resources,
            &answers.resources,
            ResourceName::as_str,
        )?,
        identities: found(
            "identity",
            &asked.identities,
            &answers.identities,
            Identity::as_str,
        )?,
    };
    if asked.names.iter().any(|name| !ids.names.contains_key(name)) {
        return Ok(LookedUp::NotDefined);
    }
    let resolved = set.resolve(&ids).zip(subject.resolve(&ids));
    Ok(resolved.map_or(LookedUp::Unused, |(set, subject)| {
        LookedUp::Ids(set, subject)
    }))
}

pub(crate) async fn look_up_relation<N: NameReader + Sync>(
    reader: &N,
    namespace: &Name,
    relation: &Name,
) -> Result<Option<RelationId>, ReadError> {
    let asked = Asked {
        names: distinct(vec![namespace, relation]),
        ..Asked::default()
    };
    let answers = reader.ids(&asked).await?;
    let ids = found("name", &asked.names, &answers.names, Name::as_str)?;
    let recorded = ids.get(namespace).zip(ids.get(relation));
    Ok(recorded.map(|(namespace, name)| RelationId {
        namespace: NamespaceId(namespace.0),
        name: *name,
    }))
}

fn found<K: Clone + Eq + Hash, V: Copy>(
    kind: &str,
    asked: &[K],
    answered: &HashMap<K, Option<V>>,
    text: fn(&K) -> &str,
) -> Result<HashMap<K, V>, ReadError> {
    let mut ids = HashMap::new();
    for key in asked {
        let Some(id) = answered.get(key) else {
            let left_out = format!("no answer for the {kind} {}", text(key));
            return Err(ReadError::BadData(left_out));
        };
        ids.extend(id.map(|id| (key.clone(), id)));
    }
    Ok(ids)
}

impl Asked {
    fn about(set: &NamedSubjectset, subject: &NamedSubject) -> Self {
        let mut names = vec![&set.resource.namespace, &set.relation];
        let mut resources = vec![&set.resource.id];
        let mut identities = Vec::new();
        match subject {
            NamedSubject::Identity(identity) => identities.push(identity),
            NamedSubject::Subjectset(nested) => {
                names.extend([&nested.resource.namespace, &nested.relation]);
                resources.push(&nested.resource.id);
            }
            NamedSubject::ResourceMember(resource) => {
                names.push(&resource.namespace);
                resources.push(&resource.id);
            }
        }
        Self {
            names: distinct(names),
            resources: distinct(resources),
            identities: distinct(identities),
        }
    }
}

fn distinct<T: Clone + Ord>(mut held: Vec<&T>) -> Vec<T> {
    held.sort();
    held.dedup();
    held.into_iter().cloned().collect()
}

impl NamedResource {
    fn resolve(&self, ids: &Ids) -> Option<Resource> {
        Some(Resource {
            namespace: NamespaceId(ids.names.get(&self.namespace)?.0),
            id: *ids.resources.get(&self.id)?,
        })
    }
}

impl NamedSubjectset {
    fn resolve(&self, ids: &Ids) -> Option<Subjectset> {
        Some(Subjectset {
            resource: self.resource.resolve(ids)?,
            relation: *ids.names.get(&self.relation)?,
        })
    }
}

impl NamedSubject {
    fn resolve(&self, ids: &Ids) -> Option<Subject> {
        match self {
            Self::Identity(identity) => {
                ids.identities.get(identity).copied().map(Subject::Identity)
            }
            Self::Subjectset(nested) => nested.resolve(ids).map(Subject::Subjectset),
            Self::ResourceMember(resource) => resource.resolve(ids).map(Subject::ResourceMember),
        }
    }
}
