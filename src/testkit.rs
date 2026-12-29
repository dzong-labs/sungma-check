//! In-memory readers for tests.

use std::collections::BTreeMap;

use crate::{
    Bytecode, FactReader, ReadError, Relation, RelationId, RelationReader, Revision, Subject,
    Subjectset,
};

#[derive(Clone, Debug)]
enum Change {
    Write(Subjectset, Subject),
    Retire(Subjectset, Subject),
    Declare(RelationId, Bytecode),
    RetireRelation(RelationId),
}

/// Every write a test's store holds, added in any order. A relation changes at
/// most once at a revision, since a namespace has one version there.
#[derive(Clone, Default, Debug)]
pub struct History(Vec<(Revision, Change)>);

impl History {
    #[must_use]
    pub fn write(self, at: Revision, set: &Subjectset, subject: &Subject) -> Self {
        self.with(at, Change::Write(set.clone(), subject.clone()))
    }

    #[must_use]
    pub fn retire(self, at: Revision, set: &Subjectset, subject: &Subject) -> Self {
        self.with(at, Change::Retire(set.clone(), subject.clone()))
    }

    /// Introduces the relation, or gives a live one a new rewrite.
    #[must_use]
    pub fn declare(self, at: Revision, id: RelationId, rewrite: Bytecode) -> Self {
        self.with(at, Change::Declare(id, rewrite))
    }

    #[must_use]
    pub fn retire_relation(self, at: Revision, id: RelationId) -> Self {
        self.with(at, Change::RetireRelation(id))
    }

    fn with(mut self, at: Revision, change: Change) -> Self {
        self.0.push((at, change));
        self
    }
}

/// Both readers over one view of a [`History`].
#[derive(Clone, Default, Debug)]
pub struct MemoryReader {
    relations: BTreeMap<RelationId, Relation>,
    facts: BTreeMap<Subjectset, BTreeMap<Subject, Revision>>,
    relation_errors: BTreeMap<RelationId, ReadError>,
    fact_errors: BTreeMap<Subjectset, ReadError>,
}

impl MemoryReader {
    #[must_use]
    pub fn new(history: &History, revision: Revision) -> Self {
        let mut changes: Vec<_> = history.0.iter().filter(|(at, _)| *at <= revision).collect();
        // Of a fact written and retired at one revision, the retirement holds.
        changes.sort_by_key(|(at, change)| (*at, matches!(change, Change::Retire(..))));
        let mut reader = Self::default();
        for (at, change) in changes {
            reader.apply(*at, change);
        }
        reader
    }

    /// Every read of the relation gives `error`.
    #[must_use]
    pub fn fail_relation(mut self, id: RelationId, error: ReadError) -> Self {
        self.relation_errors.insert(id, error);
        self
    }

    /// Every read of the facts under `set` gives `error`.
    #[must_use]
    pub fn fail_facts(mut self, set: &Subjectset, error: ReadError) -> Self {
        self.fact_errors.insert(set.clone(), error);
        self
    }

    fn apply(&mut self, at: Revision, change: &Change) {
        match change {
            Change::Write(set, subject) => {
                let stored = self.facts.entry(set.clone()).or_default();
                stored.insert(subject.clone(), at);
            }
            Change::Retire(set, subject) => {
                if let Some(stored) = self.facts.get_mut(set) {
                    stored.remove(subject);
                }
            }
            Change::Declare(id, rewrite) => {
                let epoch = self.relations.get(id).map_or(at, |live| live.epoch);
                let relation = Relation {
                    id: *id,
                    epoch,
                    rewrite: rewrite.clone(),
                };
                self.relations.insert(*id, relation);
            }
            Change::RetireRelation(id) => {
                self.relations.remove(id);
            }
        }
    }

    fn stored(&self, set: &Subjectset) -> Result<Option<&BTreeMap<Subject, Revision>>, ReadError> {
        match self.fact_errors.get(set) {
            Some(error) => Err(error.clone()),
            None => Ok(self.facts.get(set)),
        }
    }
}

impl RelationReader for MemoryReader {
    async fn relation(&self, id: RelationId) -> Result<Option<Relation>, ReadError> {
        match self.relation_errors.get(&id) {
            Some(error) => Err(error.clone()),
            None => Ok(self.relations.get(&id).cloned()),
        }
    }
}

impl FactReader for MemoryReader {
    async fn subjects(&self, set: &Subjectset) -> Result<Vec<(Subject, Revision)>, ReadError> {
        let stored = self.stored(set)?.into_iter().flatten();
        Ok(stored
            .map(|(subject, written)| (subject.clone(), *written))
            .collect())
    }

    async fn subjectsets(
        &self,
        set: &Subjectset,
    ) -> Result<Vec<(Subjectset, Revision)>, ReadError> {
        let stored = self.stored(set)?.into_iter().flatten();
        Ok(stored
            .filter_map(|(subject, written)| match subject {
                Subject::Subjectset(nested) => Some((nested.clone(), *written)),
                Subject::Identity(_) | Subject::ResourceMember(_) => None,
            })
            .collect())
    }

    async fn written(
        &self,
        set: &Subjectset,
        subject: &Subject,
    ) -> Result<Option<Revision>, ReadError> {
        let stored = self.stored(set)?;
        Ok(stored.and_then(|stored| stored.get(subject)).copied())
    }
}
