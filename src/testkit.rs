//! In-memory readers for tests, and a writer of bytecode.

use std::collections::BTreeMap;

use crate::{
    Bytecode, FactReader, NameId, ReadError, Relation, RelationId, RelationReader, Revision,
    Subject, Subjectset,
};

/// A rewrite to write as bytecode. An operator with no operands writes a count
/// of zero, which [`Bytecode::new`] refuses.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Expr {
    This,
    Computed(NameId),
    FactTo { factset: NameId, name: NameId },
    Union(Vec<Expr>),
    Intersection(Vec<Expr>),
    Exclusion(Box<Expr>, Box<Expr>),
}

impl Expr {
    #[must_use]
    pub fn words(&self) -> Vec<u32> {
        let mut words = Vec::new();
        self.write(&mut words);
        words
    }

    fn write(&self, words: &mut Vec<u32>) {
        match self {
            Self::This => words.push(1),
            Self::Computed(name) => words.extend([2, name.0]),
            Self::FactTo { factset, name } => words.extend([3, factset.0, name.0]),
            Self::Union(operands) => write_counted(4, operands, words),
            Self::Intersection(operands) => write_counted(5, operands, words),
            Self::Exclusion(base, excluded) => {
                words.push(6);
                base.write(words);
                excluded.write(words);
            }
        }
    }
}

fn write_counted(operator: u32, operands: &[Expr], words: &mut Vec<u32>) {
    words.push(operator);
    words.push(u32::try_from(operands.len()).unwrap_or(u32::MAX));
    for operand in operands {
        operand.write(words);
    }
}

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
