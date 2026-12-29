use std::{collections::HashMap, sync::Arc};

use crate::{
    Bytecode, EvaluationError, FactReader, ReadError, Relation, RelationId, RelationReader,
    Revision, Subject, Subjectset,
};

pub(crate) type List = Arc<[(Subject, Revision)]>;

#[derive(Clone)]
pub(crate) enum Rule {
    Unknown,
    Absent,
    Live { epoch: Revision, rewrite: Bytecode },
}

impl From<Relation> for Rule {
    fn from(live: Relation) -> Self {
        Self::Live {
            epoch: live.epoch,
            rewrite: live.rewrite,
        }
    }
}

pub(crate) fn relation_of(set: &Subjectset) -> RelationId {
    RelationId {
        namespace: set.resource.namespace,
        name: set.relation,
    }
}

fn revision_of(list: &[(Subject, Revision)], subject: &Subject) -> Option<Revision> {
    list.iter()
        .find(|(listed, _)| listed == subject)
        .map(|(_, written)| *written)
}

pub(crate) struct Reads<'a, R, F> {
    relations: &'a R,
    facts: &'a F,
    pub(crate) subject: &'a Subject,
    pub(crate) met: EvaluationError,
    rules: HashMap<RelationId, Rule>,
    written: HashMap<Subjectset, Option<Option<Revision>>>,
    subjectsets: HashMap<Subjectset, Option<List>>,
    subjects: HashMap<Subjectset, Option<List>>,
}

impl<'a, R, F> Reads<'a, R, F>
where
    R: RelationReader + Sync,
    F: FactReader + Sync,
{
    pub(crate) fn new(relations: &'a R, facts: &'a F, subject: &'a Subject) -> Self {
        Self {
            relations,
            facts,
            subject,
            met: EvaluationError::default(),
            rules: HashMap::new(),
            written: HashMap::new(),
            subjectsets: HashMap::new(),
            subjects: HashMap::new(),
        }
    }

    pub(crate) fn hold(&mut self, id: RelationId, live: Relation) {
        self.rules.insert(id, live.into());
    }

    fn known<T>(&mut self, read: Result<T, ReadError>) -> Option<T> {
        read.map_err(|error| self.met.note(&error)).ok()
    }

    pub(crate) async fn rule(&mut self, relation: RelationId) -> Rule {
        if let Some(rule) = self.rules.get(&relation) {
            return rule.clone();
        }
        let read = self.relations.relation(relation).await;
        let rule = match self.known(read) {
            Some(Some(live)) => live.into(),
            Some(None) => Rule::Absent,
            None => Rule::Unknown,
        };
        self.rules.insert(relation, rule.clone());
        rule
    }

    pub(crate) async fn written(&mut self, set: &Subjectset) -> Option<Option<Revision>> {
        let asked = self.subject;
        let asks_subjectset = matches!(asked, Subject::Subjectset(_));
        if let Some(Some(all)) = self.subjects.get(set) {
            return Some(revision_of(all, asked));
        }
        if asks_subjectset && let Some(Some(sets)) = self.subjectsets.get(set) {
            return Some(revision_of(sets, asked));
        }
        if let Some(found) = self.read_written(set).await {
            return Some(found);
        }
        if asks_subjectset && let Some(sets) = self.read_subjectsets(set).await {
            return Some(revision_of(&sets, asked));
        }
        let all = self.read_subjects(set).await?;
        Some(revision_of(&all, asked))
    }

    pub(crate) async fn nested(&mut self, set: &Subjectset) -> Option<List> {
        if let Some(Some(all)) = self.subjects.get(set) {
            return Some(Arc::clone(all));
        }
        match self.read_subjectsets(set).await {
            Some(sets) => Some(sets),
            None => self.read_subjects(set).await,
        }
    }

    pub(crate) async fn all(&mut self, set: &Subjectset) -> (List, bool) {
        if let Some(all) = self.read_subjects(set).await {
            return (all, true);
        }
        let sets = self.read_subjectsets(set).await;
        let unlisted = match self.subject {
            Subject::Identity(_) => false,
            Subject::Subjectset(_) => sets.is_none(),
            Subject::ResourceMember(_) => true,
        };
        let mut known = sets.map(|sets| sets.to_vec()).unwrap_or_default();
        if unlisted && let Some(Some(written)) = self.read_written(set).await {
            known.push((self.subject.clone(), written));
        }
        (known.into(), false)
    }

    async fn read_written(&mut self, set: &Subjectset) -> Option<Option<Revision>> {
        if let Some(&written) = self.written.get(set) {
            return written;
        }
        let read = self.facts.written(set, self.subject).await;
        let written = self.known(read);
        self.written.insert(set.clone(), written);
        written
    }

    async fn read_subjectsets(&mut self, set: &Subjectset) -> Option<List> {
        if let Some(sets) = self.subjectsets.get(set) {
            return sets.clone();
        }
        let read = self.facts.subjectsets(set).await;
        let sets = self.known(read).map(|sets| {
            sets.into_iter()
                .map(|(set, written)| (Subject::Subjectset(set), written))
                .collect::<List>()
        });
        self.subjectsets.insert(set.clone(), sets.clone());
        sets
    }

    async fn read_subjects(&mut self, set: &Subjectset) -> Option<List> {
        if let Some(all) = self.subjects.get(set) {
            return all.clone();
        }
        let read = self.facts.subjects(set).await;
        let all = self.known(read).map(List::from);
        self.subjects.insert(set.clone(), all.clone());
        all
    }
}
