use std::{
    collections::{BTreeMap, HashMap},
    pin::pin,
    sync::{Arc, Mutex, PoisonError},
    task::{Context, Poll, Waker},
};

use crate::{
    Bytecode, Event, EventStore, FactReader, Name, NameId, NameReader, ReadError, Recording,
    Relation, RelationId, RelationReader, Revision, Subject, Subjectset,
};

pub fn spin_on<T>(future: impl Future<Output = T>) -> T {
    let mut future = pin!(future);
    let mut context = Context::from_waker(Waker::noop());
    loop {
        if let Poll::Ready(output) = future.as_mut().poll(&mut context) {
            return output;
        }
    }
}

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
        changes.sort_by_key(|(at, change)| (*at, matches!(change, Change::Retire(..))));
        let mut reader = Self::default();
        for (at, change) in changes {
            reader.apply(*at, change);
        }
        reader
    }

    #[must_use]
    pub fn fail_relation(mut self, id: RelationId, error: ReadError) -> Self {
        self.relation_errors.insert(id, error);
        self
    }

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

#[derive(Clone, Default, Debug)]
pub struct MemoryNames {
    ids: HashMap<Name, NameId>,
    error: Option<ReadError>,
    unanswered: Option<Name>,
    calls: Arc<Mutex<Vec<Vec<Name>>>>,
}

impl MemoryNames {
    #[must_use]
    pub fn record(mut self, name: &str, id: NameId) -> Self {
        self.ids.insert(Name::new(name), id);
        self
    }

    #[must_use]
    pub fn fail(mut self, error: ReadError) -> Self {
        self.error = Some(error);
        self
    }

    #[must_use]
    pub fn leave_out(mut self, name: &str) -> Self {
        self.unanswered = Some(Name::new(name));
        self
    }

    #[must_use]
    pub fn calls(&self) -> Vec<Vec<Name>> {
        let calls = self.calls.lock().unwrap_or_else(PoisonError::into_inner);
        calls.clone()
    }
}

impl NameReader for MemoryNames {
    async fn ids(&self, names: &[Name]) -> Result<HashMap<Name, Option<NameId>>, ReadError> {
        {
            let mut calls = self.calls.lock().unwrap_or_else(PoisonError::into_inner);
            calls.push(names.to_vec());
        }
        if let Some(error) = &self.error {
            return Err(error.clone());
        }
        Ok(names
            .iter()
            .filter(|name| self.unanswered.as_ref() != Some(*name))
            .map(|name| (name.clone(), self.ids.get(name).copied()))
            .collect())
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub enum Keeping {
    #[default]
    Up,
    Down,
    Unacknowledged,
}

#[derive(Clone, Default, Debug)]
pub struct MemoryEventStore {
    events: Arc<Mutex<Vec<Event>>>,
    keeping: Keeping,
}

impl MemoryEventStore {
    #[must_use]
    pub fn keeping(mut self, keeping: Keeping) -> Self {
        self.keeping = keeping;
        self
    }

    #[must_use]
    pub fn events(&self) -> Vec<Event> {
        let events = self.events.lock().unwrap_or_else(PoisonError::into_inner);
        events.clone()
    }
}

impl EventStore for MemoryEventStore {
    async fn record(&self, event: Event) -> Recording {
        if self.keeping != Keeping::Down {
            let mut events = self.events.lock().unwrap_or_else(PoisonError::into_inner);
            events.push(event);
        }
        match self.keeping {
            Keeping::Up => Recording::Acknowledged,
            Keeping::Down | Keeping::Unacknowledged => Recording::Failed,
        }
    }
}
