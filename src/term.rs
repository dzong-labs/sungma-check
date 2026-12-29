use std::collections::HashSet;

use crate::Fact;

pub(crate) type NodeId = usize;
pub(crate) type FactId = usize;
pub(crate) type ProofId = usize;

#[derive(Clone, Copy)]
pub(crate) enum Value {
    No,
    Unknown,
    Member(ProofId),
}

#[derive(Clone, Copy)]
pub(crate) enum Term {
    Is(Value),
    Open(NodeId),
}

#[derive(Clone, Copy)]
pub(crate) enum Node {
    Var(usize),
    Or(Term, Term),
    And(Term, Term),
    Diff(Term, Term),
    Cite(FactId, Term),
}

#[derive(Clone, Copy)]
pub(crate) enum Proof {
    Own(FactId),
    Cite(FactId, ProofId),
    Both(ProofId, ProofId),
}

#[derive(Default)]
pub(crate) struct Terms {
    nodes: Vec<Node>,
    proofs: Vec<Proof>,
    facts: Vec<Fact>,
}

impl Terms {
    pub(crate) fn fact(&mut self, fact: Fact) -> FactId {
        self.facts.push(fact);
        self.facts.len() - 1
    }

    pub(crate) fn proof(&mut self, proof: Proof) -> ProofId {
        self.proofs.push(proof);
        self.proofs.len() - 1
    }

    pub(crate) fn open(&mut self, node: Node) -> Term {
        self.nodes.push(node);
        Term::Open(self.nodes.len() - 1)
    }

    pub(crate) fn node(&self, id: NodeId) -> Option<Node> {
        self.nodes.get(id).copied()
    }

    pub(crate) fn or(&mut self, a: Term, b: Term) -> Term {
        match (a, b) {
            (Term::Is(Value::Member(_)), _)
            | (_, Term::Is(Value::No))
            | (Term::Is(Value::Unknown), Term::Is(Value::Unknown)) => a,
            (_, Term::Is(Value::Member(_))) | (Term::Is(Value::No), _) => b,
            _ => self.open(Node::Or(a, b)),
        }
    }

    pub(crate) fn and(&mut self, a: Term, b: Term) -> Term {
        match (a, b) {
            (Term::Is(Value::No), _) => a,
            (_, Term::Is(Value::No)) => b,
            (Term::Is(Value::Member(g)), Term::Is(Value::Member(h))) => {
                Term::Is(Value::Member(self.proof(Proof::Both(g, h))))
            }
            (Term::Is(_), Term::Is(_)) => Term::Is(Value::Unknown),
            _ => self.open(Node::And(a, b)),
        }
    }

    pub(crate) fn diff(&mut self, a: Term, b: Term) -> Term {
        match (a, b) {
            (Term::Is(Value::No), _) | (_, Term::Is(Value::No)) => a,
            (_, Term::Is(Value::Member(_))) => Term::Is(Value::No),
            (Term::Is(_), Term::Is(Value::Unknown)) => Term::Is(Value::Unknown),
            _ => self.open(Node::Diff(a, b)),
        }
    }

    pub(crate) fn cite(&mut self, fact: Fact, term: Term) -> Term {
        match term {
            Term::Is(Value::No | Value::Unknown) => term,
            Term::Is(Value::Member(proof)) => {
                let fact = self.fact(fact);
                Term::Is(Value::Member(self.proof(Proof::Cite(fact, proof))))
            }
            Term::Open(_) => {
                let fact = self.fact(fact);
                self.open(Node::Cite(fact, term))
            }
        }
    }

    pub(crate) fn grounds(&self, proof: ProofId) -> Vec<Fact> {
        let mut grounds = Vec::new();
        let mut cited = HashSet::new();
        let mut visited = HashSet::new();
        let mut waiting = vec![proof];
        while let Some(id) = waiting.pop() {
            if !visited.insert(id) {
                continue;
            }
            let fact = match self.proofs.get(id) {
                Some(&Proof::Own(fact)) => Some(fact),
                Some(&Proof::Cite(fact, rest)) => {
                    waiting.push(rest);
                    Some(fact)
                }
                Some(&Proof::Both(left, right)) => {
                    waiting.extend([right, left]);
                    None
                }
                None => None,
            };
            if let Some(fact) = fact.and_then(|fact| self.facts.get(fact))
                && cited.insert(fact)
            {
                grounds.push(fact.clone());
            }
        }
        grounds
    }
}

#[cfg(test)]
mod tests {
    use super::{Node, Term, Terms, Value};

    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Kind {
        No,
        Unknown,
        Member,
        Open,
    }
    use Kind::{Member, No, Open, Unknown};

    fn term(terms: &mut Terms, kind: Kind) -> Term {
        match kind {
            No => Term::Is(Value::No),
            Unknown => Term::Is(Value::Unknown),
            Member => Term::Is(Value::Member(0)),
            Open => terms.open(Node::Var(0)),
        }
    }

    fn kind(term: Term) -> Kind {
        match term {
            Term::Is(Value::No) => No,
            Term::Is(Value::Unknown) => Unknown,
            Term::Is(Value::Member(_)) => Member,
            Term::Open(_) => Open,
        }
    }

    fn folds(combine: fn(&mut Terms, Term, Term) -> Term, table: &[(Kind, Kind, Kind)]) {
        for &(a, b, expected) in table {
            let mut terms = Terms::default();
            let a_term = term(&mut terms, a);
            let b_term = term(&mut terms, b);
            let built = terms.nodes.len();
            let found = combine(&mut terms, a_term, b_term);
            assert_eq!(kind(found), expected, "{a:?} with {b:?}");
            if expected != Open {
                assert_eq!(terms.nodes.len(), built, "{a:?} with {b:?}");
            }
        }
    }

    #[test]
    fn a_settled_union_is_folded() {
        folds(
            Terms::or,
            &[
                (No, No, No),
                (No, Unknown, Unknown),
                (No, Member, Member),
                (Unknown, No, Unknown),
                (Unknown, Unknown, Unknown),
                (Unknown, Member, Member),
                (Member, No, Member),
                (Member, Unknown, Member),
                (Member, Member, Member),
                (Member, Open, Member),
                (Open, Member, Member),
                (No, Open, Open),
                (Open, No, Open),
                (Unknown, Open, Open),
            ],
        );
    }

    #[test]
    fn a_settled_intersection_is_folded() {
        folds(
            Terms::and,
            &[
                (No, No, No),
                (No, Unknown, No),
                (No, Member, No),
                (Unknown, No, No),
                (Unknown, Unknown, Unknown),
                (Unknown, Member, Unknown),
                (Member, No, No),
                (Member, Unknown, Unknown),
                (Member, Member, Member),
                (No, Open, No),
                (Open, No, No),
                (Member, Open, Open),
                (Open, Unknown, Open),
            ],
        );
    }

    #[test]
    fn a_settled_exclusion_is_folded() {
        folds(
            Terms::diff,
            &[
                (No, No, No),
                (No, Unknown, No),
                (No, Member, No),
                (Unknown, No, Unknown),
                (Unknown, Unknown, Unknown),
                (Unknown, Member, No),
                (Member, No, Member),
                (Member, Unknown, Unknown),
                (Member, Member, No),
                (No, Open, No),
                (Open, No, Open),
                (Open, Member, No),
                (Member, Open, Open),
                (Open, Unknown, Open),
            ],
        );
    }
}
