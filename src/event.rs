use std::future::Future;

use crate::{Fact, Identity, NamedSubject, NamedSubjectset, Revision};

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Question {
    pub set: NamedSubjectset,
    pub subject: NamedSubject,
    pub floor: Option<Revision>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CheckResult {
    Member(Revision),
    NotMember(Revision),
    Error { retry: bool },
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Reason {
    FailedRead,
    BadData,
    TokenAhead,
    Limit,
    Contradictory,
    NotDefined,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct EventId(pub u128);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ProcessId(pub u128);

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Event {
    pub id: EventId,
    pub process: ProcessId,
    pub number: u64,
    pub caller: Identity,
    pub question: Question,
    pub result: CheckResult,
    pub revision: Option<Revision>,
    pub grounds: Vec<Fact>,
    pub reasons: Vec<Reason>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Recording {
    Acknowledged,
    Failed,
}

pub trait EventStore {
    fn record(&self, event: Event) -> impl Future<Output = Recording> + Send;
}
