use std::{collections::HashMap, error::Error, fmt, mem, ops::RangeFrom};

use crate::{
    Bytecode, Fact, FactReader, NameId, ReadError, Relation, RelationReader, Revision, Rewrite,
    Subject, Subjectset,
    reads::{List, Reads, Rule, relation_of},
    solve::{Walked, solve},
    term::{Node, Proof, Term, Terms, Value},
};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct DepthLimit(pub u32);

impl Default for DepthLimit {
    fn default() -> Self {
        Self(100)
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Verdict {
    Member(Vec<Fact>),
    NotMember,
}

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct EvaluationError {
    pub failed_read: bool,
    pub bad_data: bool,
    pub limit_passed: bool,
}

impl EvaluationError {
    #[must_use]
    pub fn contradictory(self) -> bool {
        self == Self::default()
    }

    #[must_use]
    pub fn retry(self) -> bool {
        self.failed_read
    }

    pub(crate) fn both(self, other: Self) -> Self {
        let Self {
            failed_read,
            bad_data,
            limit_passed,
        } = other;
        let Self {
            failed_read: also_failed_read,
            bad_data: also_bad_data,
            limit_passed: also_limit_passed,
        } = self;
        Self {
            failed_read: failed_read || also_failed_read,
            bad_data: bad_data || also_bad_data,
            limit_passed: limit_passed || also_limit_passed,
        }
    }

    pub(crate) fn note(&mut self, error: &ReadError) {
        match error {
            ReadError::Failed(_) => self.failed_read = true,
            ReadError::BadData(_) => self.bad_data = true,
        }
    }
}

impl fmt::Display for EvaluationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let reasons: Vec<_> = [
            (self.failed_read, "a read failed"),
            (self.bad_data, "a read gave bad data"),
            (self.limit_passed, "the depth limit was passed"),
            (self.contradictory(), "the membership is contradictory"),
        ]
        .into_iter()
        .filter_map(|(met, reason)| met.then_some(reason))
        .collect();
        write!(f, "no verdict: {}", reasons.join(", "))
    }
}

impl Error for EvaluationError {}

pub async fn evaluate<R, F>(
    relations: &R,
    facts: &F,
    set: &Subjectset,
    subject: &Subject,
    limit: DepthLimit,
) -> Result<Verdict, EvaluationError>
where
    R: RelationReader + Sync,
    F: FactReader + Sync,
{
    let (verdict, met) = evaluate_noting(relations, facts, set, None, subject, limit).await;
    verdict.ok_or(met)
}

pub(crate) async fn evaluate_noting<R, F>(
    relations: &R,
    facts: &F,
    set: &Subjectset,
    live: Option<Relation>,
    subject: &Subject,
    limit: DepthLimit,
) -> (Option<Verdict>, EvaluationError)
where
    R: RelationReader + Sync,
    F: FactReader + Sync,
{
    let mut evaluation = Evaluation {
        reads: Reads::new(relations, facts, subject),
        limit,
        numbers: HashMap::new(),
        walked: Vec::new(),
        pending: Vec::new(),
        terms: Terms::default(),
    };
    if let Some(live) = live {
        evaluation.reads.hold(relation_of(set), live);
    }
    let verdict = match evaluation.run(set.clone()).await {
        Ok(Value::Member(proof)) => Some(Verdict::Member(evaluation.terms.grounds(proof))),
        Ok(Value::No) => Some(Verdict::NotMember),
        Ok(Value::Unknown) | Err(Halt) => None,
    };
    (verdict, evaluation.reads.met)
}

struct Halt;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Judgment {
    Counts,
    Unjudged,
    Orphaned,
}

#[derive(Clone, Copy)]
struct Ref {
    term: Term,
    lowest_unsolved: Option<usize>,
}

impl Ref {
    const NO: Self = Self::of(Value::No);
    const UNKNOWN: Self = Self::of(Value::Unknown);

    const fn of(value: Value) -> Self {
        Self {
            term: Term::Is(value),
            lowest_unsolved: None,
        }
    }

    fn is_member(self) -> bool {
        matches!(self.term, Term::Is(Value::Member(_)))
    }

    fn is_no(self) -> bool {
        matches!(self.term, Term::Is(Value::No))
    }

    fn value(self) -> Value {
        match self.term {
            Term::Is(value) => value,
            Term::Open(_) => Value::Unknown,
        }
    }

    fn combine(self, other: Self, term: Term) -> Self {
        let lowest_unsolved = self
            .lowest_unsolved
            .into_iter()
            .chain(other.lowest_unsolved)
            .min();
        Self {
            term,
            lowest_unsolved,
        }
    }
}

struct Lead {
    subject: Subject,
    written: Revision,
    to: Subjectset,
}

struct Leads {
    under: Subjectset,
    listed: List,
    unread: RangeFrom<usize>,
    through: Option<NameId>,
    so_far: Ref,
}

impl Leads {
    fn next_lead(&mut self) -> Option<Lead> {
        loop {
            let (subject, written) = self.listed.get(self.unread.next()?)?.clone();
            let to = match (self.through, &subject) {
                (None, Subject::Subjectset(set)) => set.clone(),
                (Some(relation), Subject::Subjectset(set)) => set.resource.subjectset(relation),
                (Some(relation), Subject::ResourceMember(resource)) => {
                    resource.subjectset(relation)
                }
                (None, Subject::ResourceMember(_)) | (_, Subject::Identity(_)) => continue,
            };
            return Some(Lead {
                subject,
                written,
                to,
            });
        }
    }
}

enum Waiting {
    Union { left: u32, so_far: Ref },
    Intersection { left: u32, so_far: Option<Ref> },
    Base,
    Excluded { base: Ref },
    Follow { leads: Leads, counted: Option<Fact> },
}

impl Waiting {
    fn held(self) -> Option<Ref> {
        match self {
            Self::Union { so_far, .. } => Some(so_far),
            Self::Intersection { so_far, .. } => so_far,
            Self::Base => None,
            Self::Excluded { base } => Some(base),
            Self::Follow { leads, .. } => Some(leads.so_far),
        }
    }
}

struct Walk {
    set: Subjectset,
    number: usize,
    depth: u32,
    code: Bytecode,
    at: usize,
    waiting: Vec<Waiting>,
    pending_before: usize,
}

enum Step {
    Operator,
    Visit(Subjectset, u32),
    Return(Ref),
}

enum Visited {
    Known(Ref),
    Enter(Walk),
}

struct Evaluation<'a, R, F> {
    reads: Reads<'a, R, F>,
    limit: DepthLimit,
    numbers: HashMap<Subjectset, usize>,
    walked: Vec<Walked>,
    pending: Vec<usize>,
    terms: Terms,
}

impl<R, F> Evaluation<'_, R, F>
where
    R: RelationReader + Sync,
    F: FactReader + Sync,
{
    async fn run(&mut self, question: Subjectset) -> Result<Value, Halt> {
        let mut walk = match self.visit(question, 0).await? {
            Visited::Known(found) => return Ok(found.value()),
            Visited::Enter(walk) => walk,
        };
        let mut below = Vec::new();
        let mut step = Step::Operator;
        loop {
            step = match step {
                Step::Operator => self.operator(&mut walk).await,
                Step::Visit(set, depth) => match self.visit(set, depth).await? {
                    Visited::Known(found) => Step::Return(found),
                    Visited::Enter(child) => {
                        below.push(mem::replace(&mut walk, child));
                        Step::Operator
                    }
                },
                Step::Return(found) => match walk.waiting.pop() {
                    Some(waiting) => self.resume(&mut walk, waiting, found).await,
                    None => {
                        let found = self.close(&walk, found, below.is_empty());
                        match below.pop() {
                            Some(parent) => walk = parent,
                            None => return Ok(found.value()),
                        }
                        Step::Return(found)
                    }
                },
            };
        }
    }

    async fn visit(&mut self, set: Subjectset, depth: u32) -> Result<Visited, Halt> {
        if let Some(&number) = self.numbers.get(&set) {
            let found = match self.walked.get(number) {
                Some(&Walked::Done(value)) => Ref::of(value),
                _ => Ref {
                    term: self.terms.open(Node::Var(number)),
                    lowest_unsolved: Some(number),
                },
            };
            return Ok(Visited::Known(found));
        }
        if depth > self.limit.0 {
            self.reads.met.limit_passed = true;
            return Err(Halt);
        }
        let number = self.walked.len();
        self.numbers.insert(set.clone(), number);
        let value = match self.reads.rule(relation_of(&set)).await {
            Rule::Unknown => Value::Unknown,
            Rule::Absent => Value::No,
            Rule::Live { rewrite, .. } => {
                self.walked.push(Walked::Walking);
                return Ok(Visited::Enter(Walk {
                    set,
                    number,
                    depth,
                    code: rewrite,
                    at: 0,
                    waiting: Vec::new(),
                    pending_before: self.pending.len(),
                }));
            }
        };
        self.walked.push(Walked::Done(value));
        Ok(Visited::Known(Ref::of(value)))
    }

    async fn operator(&mut self, walk: &mut Walk) -> Step {
        let (rewrite, after) = match walk.code.operator_at(walk.at) {
            Ok(operator) => operator,
            Err(error) => return self.fault(walk, &error, Ref::UNKNOWN),
        };
        walk.at = after;
        match rewrite {
            Rewrite::This => self.this(walk).await,
            Rewrite::Computed(relation) => {
                Step::Visit(walk.set.resource.subjectset(relation), walk.depth)
            }
            Rewrite::FactTo { factset, name } => self.fact_to(walk, factset, name).await,
            Rewrite::Union(operands) => {
                walk.waiting.push(Waiting::Union {
                    left: operands.remaining() - 1,
                    so_far: Ref::NO,
                });
                Step::Operator
            }
            Rewrite::Intersection(operands) => {
                walk.waiting.push(Waiting::Intersection {
                    left: operands.remaining() - 1,
                    so_far: None,
                });
                Step::Operator
            }
            Rewrite::Exclusion(_) => {
                walk.waiting.push(Waiting::Base);
                Step::Operator
            }
        }
    }

    async fn resume(&mut self, walk: &mut Walk, waiting: Waiting, found: Ref) -> Step {
        match waiting {
            Waiting::Union { left, so_far } => {
                let so_far = self.or(so_far, found);
                if so_far.is_member() || left == 0 {
                    self.skip(walk, left, so_far)
                } else {
                    walk.waiting.push(Waiting::Union {
                        left: left - 1,
                        so_far,
                    });
                    Step::Operator
                }
            }
            Waiting::Intersection { left, so_far } => {
                let so_far = match so_far {
                    Some(so_far) => self.and(so_far, found),
                    None => found,
                };
                if so_far.is_no() || left == 0 {
                    self.skip(walk, left, so_far)
                } else {
                    walk.waiting.push(Waiting::Intersection {
                        left: left - 1,
                        so_far: Some(so_far),
                    });
                    Step::Operator
                }
            }
            Waiting::Base => {
                if found.is_no() {
                    self.skip(walk, 1, found)
                } else {
                    walk.waiting.push(Waiting::Excluded { base: found });
                    Step::Operator
                }
            }
            Waiting::Excluded { base } => {
                let term = self.terms.diff(base.term, found.term);
                Step::Return(base.combine(found, term))
            }
            Waiting::Follow { mut leads, counted } => {
                let reached = match counted {
                    Some(fact) => Ref {
                        term: self.terms.cite(fact, found.term),
                        ..found
                    },
                    None => self.and(Ref::UNKNOWN, found),
                };
                leads.so_far = self.or(leads.so_far, reached);
                self.follow(walk, leads).await
            }
        }
    }

    fn or(&mut self, a: Ref, b: Ref) -> Ref {
        let term = self.terms.or(a.term, b.term);
        a.combine(b, term)
    }

    fn and(&mut self, a: Ref, b: Ref) -> Ref {
        let term = self.terms.and(a.term, b.term);
        a.combine(b, term)
    }

    fn skip(&mut self, walk: &mut Walk, operands: u32, found: Ref) -> Step {
        match walk.code.move_past(&mut walk.at, operands) {
            Ok(()) => Step::Return(found),
            Err(error) => self.fault(walk, &error, found),
        }
    }

    fn fault(&mut self, walk: &mut Walk, error: &ReadError, found: Ref) -> Step {
        self.reads.met.note(error);
        let lowest_unsolved = walk
            .waiting
            .drain(..)
            .filter_map(Waiting::held)
            .chain([found])
            .filter_map(|held| held.lowest_unsolved)
            .min();
        Step::Return(Ref {
            lowest_unsolved,
            ..Ref::UNKNOWN
        })
    }

    async fn this(&mut self, walk: &mut Walk) -> Step {
        let under = walk.set.clone();
        let direct = match self.reads.written(&under).await {
            Some(written) => self.own(&under, written).await,
            None => Value::Unknown,
        };
        let so_far = Ref::of(direct);
        if so_far.is_member() {
            return Step::Return(so_far);
        }
        let Some(listed) = self.reads.nested(&under).await else {
            return Step::Return(Ref::UNKNOWN);
        };
        let leads = Leads {
            under,
            listed,
            unread: 0..,
            through: None,
            so_far,
        };
        self.follow(walk, leads).await
    }

    async fn own(&mut self, under: &Subjectset, written: Option<Revision>) -> Value {
        let Some(written) = written else {
            return Value::No;
        };
        let asked = self.reads.subject;
        match self.judge(under, asked, written).await {
            Judgment::Counts => {
                let fact = self.terms.fact(Fact {
                    set: under.clone(),
                    subject: asked.clone(),
                });
                Value::Member(self.terms.proof(Proof::Own(fact)))
            }
            Judgment::Unjudged => Value::Unknown,
            Judgment::Orphaned => Value::No,
        }
    }

    async fn fact_to(&mut self, walk: &mut Walk, factset: NameId, name: NameId) -> Step {
        let under = walk.set.resource.subjectset(factset);
        if matches!(self.reads.rule(relation_of(&under)).await, Rule::Absent) {
            return Step::Return(Ref::NO);
        }
        let (listed, complete) = self.reads.all(&under).await;
        let leads = Leads {
            under,
            listed,
            unread: 0..,
            through: Some(name),
            so_far: if complete { Ref::NO } else { Ref::UNKNOWN },
        };
        self.follow(walk, leads).await
    }

    async fn follow(&mut self, walk: &mut Walk, mut leads: Leads) -> Step {
        while !leads.so_far.is_member() {
            let Some(lead) = leads.next_lead() else {
                break;
            };
            let judgment = self.judge(&leads.under, &lead.subject, lead.written).await;
            if judgment == Judgment::Orphaned {
                continue;
            }
            let counted = (judgment == Judgment::Counts).then(|| Fact {
                set: leads.under.clone(),
                subject: lead.subject,
            });
            walk.waiting.push(Waiting::Follow { leads, counted });
            return Step::Visit(lead.to, walk.depth.saturating_add(1));
        }
        Step::Return(leads.so_far)
    }

    async fn judge(
        &mut self,
        under: &Subjectset,
        subject: &Subject,
        written: Revision,
    ) -> Judgment {
        let of_subject = match subject {
            Subject::Subjectset(set) => Some(relation_of(set)),
            Subject::Identity(_) | Subject::ResourceMember(_) => None,
        };
        let mut judgment = Judgment::Counts;
        for relation in [Some(relation_of(under)), of_subject].into_iter().flatten() {
            match self.reads.rule(relation).await {
                Rule::Live { epoch, .. } if epoch <= written => {}
                Rule::Live { .. } | Rule::Absent => return Judgment::Orphaned,
                Rule::Unknown => judgment = Judgment::Unjudged,
            }
        }
        judgment
    }

    fn close(&mut self, walk: &Walk, found: Ref, is_question: bool) -> Ref {
        let number = walk.number;
        let state = match found.term {
            Term::Is(value) => Walked::Done(value),
            Term::Open(body) => {
                self.pending.push(number);
                Walked::Pending(body)
            }
        };
        if let Some(slot) = self.walked.get_mut(number) {
            *slot = state;
        }
        if found.lowest_unsolved.is_some_and(|lowest| lowest < number) {
            return found;
        }
        if is_question && let Term::Is(value) = found.term {
            return Ref::of(value);
        }
        let waiting = self.pending.split_off(walk.pending_before);
        solve(&mut self.terms, &mut self.walked, &waiting);
        match self.walked.get(number) {
            Some(&Walked::Done(value)) => Ref::of(value),
            _ => Ref::UNKNOWN,
        }
    }
}

#[cfg(test)]
#[cfg(feature = "testkit")]
mod tests {
    use super::{DepthLimit, EvaluationError, Verdict, evaluate};
    use crate::{
        Bytecode, Identity, NameId, NamespaceId, Resource, ResourceId, Revision, Subject,
        testkit::{History, MemoryReader, spin_on},
    };

    const QUESTION: NameId = NameId(1);
    const FIRST: NameId = NameId(2);
    const BROKEN: NameId = NameId(3);
    const BEHIND: NameId = NameId(4);
    const OWNER: NameId = NameId(5);

    const BAD_DATA: EvaluationError = EvaluationError {
        failed_read: false,
        bad_data: true,
        limit_passed: false,
    };

    fn outcome(rewrites: &[(NameId, &[u32])]) -> Result<Option<bool>, EvaluationError> {
        let resource = Resource {
            namespace: NamespaceId(1),
            id: ResourceId::new("x"),
        };
        let alice = Subject::Identity(Identity::new("alice"));
        let history = rewrites
            .iter()
            .fold(History::default(), |history, (name, words)| {
                let id = crate::RelationId {
                    namespace: resource.namespace,
                    name: *name,
                };
                history.declare(Revision(1), id, Bytecode::unchecked(words))
            })
            .write(Revision(2), &resource.subjectset(OWNER), &alice);
        let reader = MemoryReader::new(&history, Revision(2));
        let set = resource.subjectset(QUESTION);
        let check = evaluate(&reader, &reader, &set, &alice, DepthLimit::default());
        spin_on(check).map(|verdict| Some(matches!(verdict, Verdict::Member(_))))
    }

    #[test]
    fn a_rewrite_that_cannot_be_walked_leaves_its_subjectset_unknown() {
        for words in [&[9][..], &[4, 2, 1], &[5, 2, 2, 5, 9], &[4, 2, 2, 5, 9]] {
            let rewrites = [(QUESTION, words), (OWNER, &[1])];
            assert_eq!(outcome(&rewrites), Err(BAD_DATA), "{words:?}");
        }
    }

    #[test]
    fn the_check_goes_on_past_a_rewrite_that_cannot_be_walked() {
        let either = [4, 2, 2, BROKEN.0, 2, OWNER.0];
        let rewrites = [(QUESTION, &either[..]), (BROKEN, &[9]), (OWNER, &[1])];
        assert_eq!(outcome(&rewrites), Ok(Some(true)));
    }

    #[test]
    fn a_broken_rewrite_inside_a_loop_leaves_the_loop_to_its_first_subjectset() {
        let both = [5, 2, 2, FIRST.0, 2, BEHIND.0];
        let first = [4, 2, 2, BROKEN.0, 2, OWNER.0];
        let broken = [4, 2, 2, BEHIND.0, 9];
        let behind = [2, FIRST.0];
        let rewrites = [
            (QUESTION, &both[..]),
            (FIRST, &first),
            (BROKEN, &broken),
            (BEHIND, &behind),
            (OWNER, &[1]),
        ];
        assert_eq!(outcome(&rewrites), Ok(Some(true)));
    }
}
