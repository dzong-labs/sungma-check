use std::{cmp::Ordering, collections::HashMap};

use crate::term::{FactId, Node, NodeId, Proof, ProofId, Term, Terms, Value};

#[derive(Clone, Copy)]
pub(crate) enum Walked {
    Walking,
    Pending(NodeId),
    Done(Value),
}

#[derive(Clone, Copy)]
enum Gate {
    Is(Value),
    Same(usize),
    Either(usize, usize),
    Both(usize, usize),
    Unless { base: usize, excluded: usize },
    Cite(FactId, usize),
}

impl Gate {
    fn inputs(self) -> [Option<usize>; 2] {
        match self {
            Self::Is(_) => [None, None],
            Self::Same(of) | Self::Cite(_, of) | Self::Unless { base: of, .. } => [Some(of), None],
            Self::Either(a, b) | Self::Both(a, b) => [Some(a), Some(b)],
        }
    }
}

#[derive(Clone, Copy)]
enum Side {
    Lower,
    Upper,
}

struct Bound {
    held: Vec<bool>,
    order: Vec<usize>,
}

fn holds(held: &[bool], gate: usize) -> bool {
    held.get(gate).copied().unwrap_or_default()
}

#[derive(Default)]
struct Circuit {
    gates: Vec<Gate>,
    outputs: Vec<Vec<usize>>,
    placed: HashMap<NodeId, usize>,
    unbuilt: Vec<(usize, NodeId)>,
}

impl Circuit {
    fn add(&mut self, gate: Gate) -> usize {
        self.gates.push(gate);
        self.outputs.push(Vec::new());
        self.gates.len() - 1
    }

    fn gate(&mut self, term: Term) -> usize {
        let node = match term {
            Term::Is(value) => return self.add(Gate::Is(value)),
            Term::Open(node) => node,
        };
        if let Some(&gate) = self.placed.get(&node) {
            return gate;
        }
        let gate = self.add(Gate::Is(Value::No));
        self.placed.insert(node, gate);
        self.unbuilt.push((gate, node));
        gate
    }

    fn build(&mut self, terms: &Terms, walked: &[Walked]) {
        while let Some((at, node)) = self.unbuilt.pop() {
            let built = match terms.node(node) {
                Some(Node::Var(number)) => match walked.get(number) {
                    Some(&Walked::Done(value)) => Gate::Is(value),
                    Some(&Walked::Pending(body)) => Gate::Same(self.gate(Term::Open(body))),
                    Some(Walked::Walking) | None => Gate::Is(Value::Unknown),
                },
                Some(Node::Or(a, b)) => Gate::Either(self.gate(a), self.gate(b)),
                Some(Node::And(a, b)) => Gate::Both(self.gate(a), self.gate(b)),
                Some(Node::Diff(base, excluded)) => Gate::Unless {
                    base: self.gate(base),
                    excluded: self.gate(excluded),
                },
                Some(Node::Cite(fact, of)) => Gate::Cite(fact, self.gate(of)),
                None => Gate::Is(Value::Unknown),
            };
            for input in built.inputs().into_iter().flatten() {
                if let Some(outputs) = self.outputs.get_mut(input) {
                    outputs.push(at);
                }
            }
            if let Some(gate) = self.gates.get_mut(at) {
                *gate = built;
            }
        }
    }

    fn least(&self, side: Side, excluded_from: &[bool]) -> Bound {
        let mut held = vec![false; self.gates.len()];
        let mut order = Vec::new();
        let mut to_try: Vec<usize> = (0..self.gates.len()).collect();
        while let Some(at) = to_try.pop() {
            let Some(&gate) = self.gates.get(at) else {
                continue;
            };
            let now = match gate {
                Gate::Is(Value::Member(_)) => true,
                Gate::Is(Value::Unknown) => matches!(side, Side::Upper),
                Gate::Is(Value::No) => false,
                Gate::Same(of) | Gate::Cite(_, of) => holds(&held, of),
                Gate::Either(a, b) => holds(&held, a) || holds(&held, b),
                Gate::Both(a, b) => holds(&held, a) && holds(&held, b),
                Gate::Unless { base, excluded } => {
                    holds(&held, base) && !holds(excluded_from, excluded)
                }
            };
            if now
                && let Some(slot) = held.get_mut(at)
                && !*slot
            {
                *slot = true;
                order.push(at);
                to_try.extend(self.outputs.get(at).into_iter().flatten());
            }
        }
        Bound { held, order }
    }

    fn bounds(&self) -> (Bound, Bound) {
        let mut lower = Bound {
            held: vec![false; self.gates.len()],
            order: Vec::new(),
        };
        loop {
            let upper = self.least(Side::Upper, &lower.held);
            let next = self.least(Side::Lower, &upper.held);
            match next.order.len().cmp(&lower.order.len()) {
                Ordering::Greater => lower = next,
                Ordering::Less | Ordering::Equal => return (next, upper),
            }
        }
    }

    fn proofs(&self, lower: &Bound, terms: &mut Terms) -> HashMap<usize, ProofId> {
        let mut proofs = HashMap::new();
        for &at in &lower.order {
            let Some(&gate) = self.gates.get(at) else {
                continue;
            };
            let of = |input: usize| proofs.get(&input).copied();
            let proof = match gate {
                Gate::Is(Value::Member(proof)) => Some(proof),
                Gate::Is(Value::No | Value::Unknown) => None,
                Gate::Same(input) | Gate::Unless { base: input, .. } => of(input),
                Gate::Either(a, b) => of(a).or_else(|| of(b)),
                Gate::Both(a, b) => of(a)
                    .zip(of(b))
                    .map(|(a, b)| terms.proof(Proof::Both(a, b))),
                Gate::Cite(fact, input) => {
                    of(input).map(|rest| terms.proof(Proof::Cite(fact, rest)))
                }
            };
            if let Some(proof) = proof {
                proofs.insert(at, proof);
            }
        }
        proofs
    }
}

pub(crate) fn solve(terms: &mut Terms, walked: &mut [Walked], waiting: &[usize]) {
    let mut circuit = Circuit::default();
    let mut roots = Vec::new();
    for &number in waiting {
        if let Some(&Walked::Pending(body)) = walked.get(number) {
            roots.push((number, circuit.gate(Term::Open(body))));
        }
    }
    circuit.build(terms, walked);
    let (lower, upper) = circuit.bounds();
    let proofs = circuit.proofs(&lower, terms);
    for (number, gate) in roots {
        let value = match proofs.get(&gate) {
            Some(&proof) => Value::Member(proof),
            None if holds(&upper.held, gate) => Value::Unknown,
            None => Value::No,
        };
        if let Some(slot) = walked.get_mut(number) {
            *slot = Walked::Done(value);
        }
    }
}
