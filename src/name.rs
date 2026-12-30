use std::{collections::HashMap, future::Future, sync::Arc};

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

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Identity(Text);

impl Identity {
    pub fn new(identity: impl Into<Arc<str>>) -> Self {
        Self(Text::new(identity))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        self.0.as_str()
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

pub(crate) async fn look_up<N: NameReader + Sync>(
    reader: &N,
    set: &NamedSubjectset,
    subject: &NamedSubject,
) -> Result<LookedUp, ReadError> {
    let names = distinct_names(set, subject);
    let texts = distinct_texts(set, subject);
    let answers = reader.ids(&names, &texts).await?;
    if let Some(name) = names.iter().find(|name| !answers.names.contains_key(name)) {
        return Err(unanswered("name", name.as_str()));
    }
    if let Some(text) = texts.iter().find(|text| !answers.texts.contains_key(text)) {
        return Err(unanswered("resource id or identity", text.as_str()));
    }
    if names
        .iter()
        .any(|name| answers.names.get(name) == Some(&None))
    {
        return Ok(LookedUp::NotDefined);
    }
    let ids = set.resolve(&answers).zip(subject.resolve(&answers));
    Ok(ids.map_or(LookedUp::Unused, |(set, subject)| {
        LookedUp::Ids(set, subject)
    }))
}

fn unanswered(what: &str, text: &str) -> ReadError {
    ReadError::BadData(format!("no answer for the {what} {text}"))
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
        NamedSubject::Identity(identity) => &identity.0,
        NamedSubject::Subjectset(nested) => &nested.resource.id,
        NamedSubject::ResourceMember(resource) => &resource.id,
    };
    let mut held = vec![&set.resource.id, of_subject];
    held.sort();
    held.dedup();
    held.into_iter().cloned().collect()
}

impl NamedResource {
    fn resolve(&self, answers: &Answers) -> Option<Resource> {
        Some(Resource {
            namespace: NamespaceId((*answers.names.get(&self.namespace)?)?.0),
            id: ResourceId((*answers.texts.get(&self.id)?)?.0),
        })
    }
}

impl NamedSubjectset {
    fn resolve(&self, answers: &Answers) -> Option<Subjectset> {
        Some(Subjectset {
            resource: self.resource.resolve(answers)?,
            relation: (*answers.names.get(&self.relation)?)?,
        })
    }
}

impl NamedSubject {
    fn resolve(&self, answers: &Answers) -> Option<Subject> {
        match self {
            Self::Identity(identity) => {
                let id = (*answers.texts.get(&identity.0)?)?;
                Some(Subject::Identity(IdentityId(id.0)))
            }
            Self::Subjectset(nested) => nested.resolve(answers).map(Subject::Subjectset),
            Self::ResourceMember(resource) => {
                resource.resolve(answers).map(Subject::ResourceMember)
            }
        }
    }
}
