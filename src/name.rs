use std::{collections::HashMap, future::Future, sync::Arc};

use crate::{Identity, NameId, NamespaceId, ReadError, Resource, ResourceId, Subject, Subjectset};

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
pub struct NamedResource {
    pub namespace: Name,
    pub id: ResourceId,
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

pub trait NameReader {
    fn ids(
        &self,
        names: &[Name],
    ) -> impl Future<Output = Result<HashMap<Name, Option<NameId>>, ReadError>> + Send;
}

pub(crate) async fn look_up<N: NameReader + Sync>(
    reader: &N,
    set: &NamedSubjectset,
    subject: &NamedSubject,
) -> Result<Option<(Subjectset, Subject)>, ReadError> {
    let names = distinct_names(set, subject);
    let answers = reader.ids(&names).await?;
    let mut ids = HashMap::with_capacity(names.len());
    for name in names {
        match answers.get(&name) {
            Some(Some(id)) => {
                ids.insert(name, *id);
            }
            Some(None) => {}
            None => {
                let why = format!("no answer for the name {}", name.as_str());
                return Err(ReadError::BadData(why));
            }
        }
    }
    Ok(set.resolve(&ids).zip(subject.resolve(&ids)))
}

fn distinct_names(set: &NamedSubjectset, subject: &NamedSubject) -> Vec<Name> {
    let mut held = vec![&set.resource.namespace, &set.relation];
    match subject {
        NamedSubject::Identity(_) => {}
        NamedSubject::Subjectset(nested) => {
            held.extend([&nested.resource.namespace, &nested.relation]);
        }
        NamedSubject::ResourceMember(resource) => held.push(&resource.namespace),
    }
    held.sort();
    held.dedup();
    held.into_iter().cloned().collect()
}

impl NamedResource {
    fn resolve(&self, ids: &HashMap<Name, NameId>) -> Option<Resource> {
        Some(Resource {
            namespace: NamespaceId(ids.get(&self.namespace)?.0),
            id: self.id.clone(),
        })
    }
}

impl NamedSubjectset {
    fn resolve(&self, ids: &HashMap<Name, NameId>) -> Option<Subjectset> {
        Some(Subjectset {
            resource: self.resource.resolve(ids)?,
            relation: *ids.get(&self.relation)?,
        })
    }
}

impl NamedSubject {
    fn resolve(&self, ids: &HashMap<Name, NameId>) -> Option<Subject> {
        match self {
            Self::Identity(identity) => Some(Subject::Identity(identity.clone())),
            Self::Subjectset(nested) => nested.resolve(ids).map(Subject::Subjectset),
            Self::ResourceMember(resource) => resource.resolve(ids).map(Subject::ResourceMember),
        }
    }
}
