use std::{collections::HashMap, future::Future, hash::Hash, sync::Arc};

use crate::{
    IdentityId, NameId, NamespaceId, ReadError, Resource, ResourceId, Subject, Subjectset,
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
pub struct Identity(Arc<str>);

impl Identity {
    pub fn new(identity: impl Into<Arc<str>>) -> Self {
        Self(identity.into())
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }

    fn text(&self) -> Text {
        Text(Arc::clone(&self.0))
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Text(Arc<str>);

impl Text {
    pub fn new(text: impl Into<Arc<str>>) -> Self {
        Self(text.into())
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct TextId(pub u64);

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct NamedResource {
    pub namespace: Name,
    pub id: Text,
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
pub struct Answers {
    pub names: HashMap<Name, Option<NameId>>,
    pub texts: HashMap<Text, Option<TextId>>,
}

pub trait NameReader {
    fn ids(
        &self,
        names: &[Name],
        texts: &[Text],
    ) -> impl Future<Output = Result<Answers, ReadError>> + Send;
}

pub(crate) enum LookedUp {
    Ids(Subjectset, Subject),
    NotDefined,
    Unused,
}

struct Found {
    names: HashMap<Name, NameId>,
    texts: HashMap<Text, TextId>,
}

pub(crate) async fn look_up<N: NameReader + Sync>(
    reader: &N,
    set: &NamedSubjectset,
    subject: &NamedSubject,
) -> Result<LookedUp, ReadError> {
    let names = distinct_names(set, subject);
    let texts = distinct_texts(set, subject);
    let answers = reader.ids(&names, &texts).await?;
    let asked = names.len();
    let found = Found {
        names: answered(names, &answers.names, "name", Name::as_str)?,
        texts: answered(
            texts,
            &answers.texts,
            "resource id or identity",
            Text::as_str,
        )?,
    };
    if found.names.len() < asked {
        return Ok(LookedUp::NotDefined);
    }
    let ids = set.resolve(&found).zip(subject.resolve(&found));
    Ok(ids.map_or(LookedUp::Unused, |(set, subject)| {
        LookedUp::Ids(set, subject)
    }))
}

fn answered<K: Eq + Hash, V: Copy>(
    asked: Vec<K>,
    answers: &HashMap<K, Option<V>>,
    what: &str,
    text: fn(&K) -> &str,
) -> Result<HashMap<K, V>, ReadError> {
    let mut ids = HashMap::with_capacity(asked.len());
    for key in asked {
        match answers.get(&key) {
            Some(Some(id)) => {
                ids.insert(key, *id);
            }
            Some(None) => {}
            None => {
                let why = format!("no answer for the {what} {}", text(&key));
                return Err(ReadError::BadData(why));
            }
        }
    }
    Ok(ids)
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

fn distinct_texts(set: &NamedSubjectset, subject: &NamedSubject) -> Vec<Text> {
    let of_subject = match subject {
        NamedSubject::Identity(identity) => identity.text(),
        NamedSubject::Subjectset(nested) => nested.resource.id.clone(),
        NamedSubject::ResourceMember(resource) => resource.id.clone(),
    };
    let mut held = vec![set.resource.id.clone(), of_subject];
    held.sort();
    held.dedup();
    held
}

impl NamedResource {
    fn resolve(&self, found: &Found) -> Option<Resource> {
        Some(Resource {
            namespace: NamespaceId(found.names.get(&self.namespace)?.0),
            id: ResourceId(found.texts.get(&self.id)?.0),
        })
    }
}

impl NamedSubjectset {
    fn resolve(&self, found: &Found) -> Option<Subjectset> {
        Some(Subjectset {
            resource: self.resource.resolve(found)?,
            relation: *found.names.get(&self.relation)?,
        })
    }
}

impl NamedSubject {
    fn resolve(&self, found: &Found) -> Option<Subject> {
        match self {
            Self::Identity(identity) => {
                let id = found.texts.get(&identity.text())?;
                Some(Subject::Identity(IdentityId(id.0)))
            }
            Self::Subjectset(nested) => nested.resolve(found).map(Subject::Subjectset),
            Self::ResourceMember(resource) => resource.resolve(found).map(Subject::ResourceMember),
        }
    }
}
