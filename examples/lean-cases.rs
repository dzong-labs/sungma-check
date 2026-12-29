use std::{
    collections::BTreeMap,
    env,
    error::Error,
    fmt::Write as _,
    fs::File,
    io::{BufWriter, Write},
};

use sungma_check::{
    Bytecode, DepthLimit, EvaluationError, FactReader, Identity, NameId, NamespaceId, ReadError,
    Relation, RelationId, RelationReader, Resource, ResourceId, Revision, Subject, Subjectset,
    Verdict, evaluate,
    testkit::{Expr, spin_on},
};

const NAMESPACES: [u32; 2] = [1, 2];
const RESOURCES: [&str; 3] = ["a", "b", "c"];
const REVISIONS: [u64; 6] = [1, 5, 19, 20, 21, 30];
const EPOCHS: [u64; 8] = [1, 1, 1, 1, 1, 1, 5, 20];
const LIMITS: [u32; 8] = [0, 1, 2, 3, 5, 100, 100, 100];

type Failure = Box<dyn Error>;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut mixed = self.0;
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        mixed ^ (mixed >> 31)
    }

    fn below(&mut self, bound: u32) -> u32 {
        u32::try_from(self.next() % u64::from(bound.max(1))).unwrap_or_default()
    }

    fn percent(&mut self, chance: u32) -> bool {
        self.below(100) < chance
    }

    fn pick<T: Copy + Default>(&mut self, from: &[T]) -> T {
        let bound = u32::try_from(from.len()).unwrap_or(u32::MAX);
        let at = usize::try_from(self.below(bound)).unwrap_or_default();
        from.get(at).copied().unwrap_or_default()
    }
}

struct Shape {
    names: u32,
    resources: &'static [&'static str],
    depth: u32,
    held: u32,
    this: u32,
    excluded: u32,
    failing: u32,
    apart: u32,
}

impl Shape {
    fn new(rng: &mut Rng) -> Self {
        let failing = rng.pick(&[0, 0, 0, 0, 4, 10, 25]);
        Self {
            names: 2 + rng.below(3),
            resources: RESOURCES.get(..rng.pick(&[1, 2, 3])).unwrap_or_default(),
            depth: 1 + rng.below(3),
            held: 2 + rng.below(4),
            this: rng.pick(&[40, 60, 80]),
            excluded: rng.pick(&[0, 20, 40, 70]),
            failing,
            apart: if failing == 0 {
                0
            } else {
                rng.pick(&[0, 0, 25])
            },
        }
    }

    fn name(&self, rng: &mut Rng) -> NameId {
        let undeclared = u32::from(rng.percent(3)) * self.names;
        NameId(1 + rng.below(self.names) + undeclared)
    }

    fn resource(&self, rng: &mut Rng) -> Resource {
        Resource {
            id: ResourceId::new(rng.pick(self.resources)),
            namespace: NamespaceId(rng.pick(&NAMESPACES)),
        }
    }

    fn subjectset(&self, rng: &mut Rng) -> Subjectset {
        Subjectset {
            resource: self.resource(rng),
            relation: self.name(rng),
        }
    }

    fn subject(&self, rng: &mut Rng) -> Subject {
        match rng.below(10) {
            0 | 1 => Subject::Identity(Identity::new("alice")),
            2 => Subject::Identity(Identity::new("bob")),
            3 | 4 => Subject::ResourceMember(self.resource(rng)),
            _ => Subject::Subjectset(self.subjectset(rng)),
        }
    }

    fn rewrite(&self, rng: &mut Rng, depth: u32) -> Expr {
        let operator = if depth == 0 || rng.percent(35) {
            if rng.percent(self.this) {
                Expr::This
            } else if rng.percent(50) {
                Expr::Computed(NameId(0))
            } else {
                Expr::FactTo {
                    factset: NameId(0),
                    name: NameId(0),
                }
            }
        } else if rng.percent(self.excluded) {
            Expr::Exclusion(Box::new(Expr::This), Box::new(Expr::This))
        } else if rng.percent(60) {
            Expr::Union(Vec::new())
        } else {
            Expr::Intersection(Vec::new())
        };
        self.operands(rng, operator, depth.saturating_sub(1))
    }

    fn operands(&self, rng: &mut Rng, operator: Expr, below: u32) -> Expr {
        match operator {
            Expr::This => Expr::This,
            Expr::Computed(_) => Expr::Computed(self.name(rng)),
            Expr::FactTo { .. } => Expr::FactTo {
                factset: self.name(rng),
                name: self.name(rng),
            },
            Expr::Union(_) => Expr::Union(self.several(rng, below)),
            Expr::Intersection(_) => Expr::Intersection(self.several(rng, below)),
            Expr::Exclusion(..) => {
                let base = self.rewrite(rng, below);
                let excluded = self.rewrite(rng, below);
                Expr::Exclusion(Box::new(base), Box::new(excluded))
            }
        }
    }

    fn several(&self, rng: &mut Rng, depth: u32) -> Vec<Expr> {
        let count = rng.pick(&[1, 2, 2, 2, 3, 3]);
        (0..count).map(|_| self.rewrite(rng, depth)).collect()
    }
}

#[derive(Clone, Copy, Default, PartialEq)]
enum Status {
    #[default]
    Ok,
    Failed,
    Bad,
}

impl Status {
    fn failing(rng: &mut Rng, chance: u32) -> Self {
        if !rng.percent(chance) {
            Self::Ok
        } else if rng.percent(60) {
            Self::Failed
        } else {
            Self::Bad
        }
    }

    fn letter(self) -> char {
        match self {
            Self::Ok => 'o',
            Self::Failed => 'f',
            Self::Bad => 'b',
        }
    }

    fn read<T>(self, value: impl FnOnce() -> T) -> Result<T, ReadError> {
        match self {
            Self::Ok => Ok(value()),
            Self::Failed => Err(ReadError::Failed("down".into())),
            Self::Bad => Err(ReadError::BadData("garbled".into())),
        }
    }
}

#[derive(Default)]
struct Stored {
    written: Status,
    subjectsets: Status,
    subjects: Status,
    facts: Vec<(Subject, Revision)>,
}

#[derive(Default)]
struct World {
    rules: BTreeMap<RelationId, (Status, Relation)>,
    stored: BTreeMap<Subjectset, Stored>,
}

impl World {
    fn new(rng: &mut Rng, shape: &Shape, asked: &Subject) -> Result<Self, ReadError> {
        let mut world = Self::default();
        for namespace in NAMESPACES {
            for name in 1..=shape.names {
                let id = RelationId {
                    namespace: NamespaceId(namespace),
                    name: NameId(name),
                };
                let status = Status::failing(rng, shape.failing);
                if status == Status::Ok && rng.percent(6) {
                    continue;
                }
                let words = shape.rewrite(rng, shape.depth).words();
                let relation = Relation {
                    id,
                    epoch: Revision(rng.pick(&EPOCHS)),
                    rewrite: Bytecode::new(words)?,
                };
                world.rules.insert(id, (status, relation));
            }
        }
        for namespace in NAMESPACES {
            for &resource in shape.resources {
                for name in 1..=shape.names {
                    let set = Subjectset {
                        resource: Resource {
                            namespace: NamespaceId(namespace),
                            id: ResourceId::new(resource),
                        },
                        relation: NameId(name),
                    };
                    let stored = Stored::new(rng, shape, asked);
                    world.stored.insert(set, stored);
                }
            }
        }
        Ok(world)
    }

    fn status(
        &self,
        set: &Subjectset,
        of: impl FnOnce(&Stored) -> Status,
    ) -> (Status, &[(Subject, Revision)]) {
        self.stored
            .get(set)
            .map_or((Status::Ok, &[]), |stored| (of(stored), &stored.facts))
    }
}

impl Stored {
    fn new(rng: &mut Rng, shape: &Shape, asked: &Subject) -> Self {
        let mut facts: Vec<(Subject, Revision)> = Vec::new();
        for _ in 0..rng.below(shape.held + 1) {
            let subject = if rng.percent(20) {
                asked.clone()
            } else {
                shape.subject(rng)
            };
            if facts.iter().all(|(held, _)| *held != subject) {
                let bound = u32::try_from(facts.len() + 1).unwrap_or(u32::MAX);
                let at = usize::try_from(rng.below(bound)).unwrap_or_default();
                facts.insert(at, (subject, Revision(rng.pick(&REVISIONS))));
            }
        }
        let whole = Status::failing(rng, shape.failing);
        let mut stored = Self {
            written: whole,
            subjectsets: whole,
            subjects: whole,
            facts,
        };
        if rng.percent(shape.apart) {
            stored.written = Status::failing(rng, 50);
            stored.subjectsets = Status::failing(rng, 50);
            stored.subjects = Status::failing(rng, 50);
        }
        stored
    }
}

fn chain(rng: &mut Rng) -> Result<(World, Subjectset, Subject), ReadError> {
    let mut world = World::default();
    let length = 3 + rng.below(5);
    let alice = Subject::Identity(Identity::new("alice"));
    let resource = Resource {
        namespace: NamespaceId(1),
        id: ResourceId::new("a"),
    };
    let link = |name| Subjectset {
        resource: resource.clone(),
        relation: NameId(name),
    };
    for name in 1..=length {
        let id = RelationId {
            namespace: resource.namespace,
            name: NameId(name),
        };
        let first = Expr::Computed(NameId(1));
        let rewrite = if name < length {
            let next = Expr::Computed(NameId(name + 1));
            Expr::Exclusion(Box::new(Expr::This), Box::new(next))
        } else {
            match rng.below(4) {
                0 => first,
                1 => Expr::Exclusion(Box::new(Expr::This), Box::new(first)),
                _ => Expr::Intersection(vec![first, Expr::Computed(NameId(name))]),
            }
        };
        let relation = Relation {
            id,
            epoch: Revision(1),
            rewrite: Bytecode::new(rewrite.words())?,
        };
        world.rules.insert(id, (Status::Ok, relation));
        let mut stored = Stored::default();
        if rng.percent(90) {
            stored.facts.push((alice.clone(), Revision(5)));
        }
        if rng.percent(10) {
            let back = Subject::Subjectset(link(1 + rng.below(length)));
            stored.facts.push((back, Revision(5)));
        }
        world.stored.insert(link(name), stored);
    }
    let question = link(1 + rng.below(2));
    Ok((world, question, alice))
}

impl RelationReader for World {
    async fn relation(&self, id: RelationId) -> Result<Option<Relation>, ReadError> {
        match self.rules.get(&id) {
            Some((status, relation)) => status.read(|| Some(relation.clone())),
            None => Ok(None),
        }
    }
}

impl FactReader for World {
    async fn subjects(&self, set: &Subjectset) -> Result<Vec<(Subject, Revision)>, ReadError> {
        let (status, facts) = self.status(set, |stored| stored.subjects);
        status.read(|| facts.to_vec())
    }

    async fn subjectsets(
        &self,
        set: &Subjectset,
    ) -> Result<Vec<(Subjectset, Revision)>, ReadError> {
        let (status, facts) = self.status(set, |stored| stored.subjectsets);
        status.read(|| {
            facts
                .iter()
                .filter_map(|(subject, written)| match subject {
                    Subject::Subjectset(nested) => Some((nested.clone(), *written)),
                    Subject::Identity(_) | Subject::ResourceMember(_) => None,
                })
                .collect()
        })
    }

    async fn written(
        &self,
        set: &Subjectset,
        subject: &Subject,
    ) -> Result<Option<Revision>, ReadError> {
        let (status, facts) = self.status(set, |stored| stored.written);
        status.read(|| {
            facts
                .iter()
                .find(|(held, _)| held == subject)
                .map(|(_, written)| *written)
        })
    }
}

fn set_text(set: &Subjectset) -> String {
    format!(
        "{}:{}#{}",
        set.resource.namespace.0,
        set.resource.id.as_str(),
        set.relation.0
    )
}

fn subject_text(subject: &Subject) -> String {
    match subject {
        Subject::Identity(identity) => format!("@{}", identity.as_str()),
        Subject::Subjectset(set) => set_text(set),
        Subject::ResourceMember(resource) => {
            format!("{}:{}#...", resource.namespace.0, resource.id.as_str())
        }
    }
}

fn outcome_text(outcome: &Result<Verdict, EvaluationError>) -> String {
    match outcome {
        Ok(Verdict::Member(grounds)) => {
            let grounds: Vec<_> = grounds
                .iter()
                .map(|fact| format!("{}~{}", set_text(&fact.set), subject_text(&fact.subject)))
                .collect();
            format!("got=member={}", grounds.join(","))
        }
        Ok(Verdict::NotMember) => "got=not-member".into(),
        Err(error) => {
            let EvaluationError {
                failed_read,
                bad_data,
                limit_passed,
            } = *error;
            let flags: String = [
                failed_read,
                bad_data,
                limit_passed,
                error.retry(),
                error.contradictory(),
            ]
            .into_iter()
            .map(|met| if met { '1' } else { '0' })
            .collect();
            format!("got=error={flags}")
        }
    }
}

fn case(seed: u64, index: u64) -> Result<String, Failure> {
    let mut rng = Rng(Rng(seed).next() ^ Rng(index).next().rotate_left(17));
    let (world, set, subject) = if rng.percent(5) {
        chain(&mut rng)?
    } else {
        let shape = Shape::new(&mut rng);
        let set = shape.subjectset(&mut rng);
        let subject = shape.subject(&mut rng);
        (World::new(&mut rng, &shape, &subject)?, set, subject)
    };
    let limit = rng.pick(&LIMITS);
    let outcome = spin_on(evaluate(&world, &world, &set, &subject, DepthLimit(limit)));
    let mut line = format!(
        "case={index} limit={limit} set={} subject={}",
        set_text(&set),
        subject_text(&subject)
    );
    for (id, (status, relation)) in &world.rules {
        write!(line, " rule={}#{}=", id.namespace.0, id.name.0)?;
        match status {
            Status::Ok => {
                let words: Vec<_> = relation
                    .rewrite
                    .words()
                    .iter()
                    .map(u32::to_string)
                    .collect();
                write!(line, "{}={}", relation.epoch.0, words.join("."))?;
            }
            Status::Failed => line.push_str("failed"),
            Status::Bad => line.push_str("bad"),
        }
    }
    for (set, stored) in &world.stored {
        let statuses = [stored.written, stored.subjectsets, stored.subjects];
        if stored.facts.is_empty() && statuses.iter().all(|status| *status == Status::Ok) {
            continue;
        }
        let statuses: String = statuses.into_iter().map(Status::letter).collect();
        let facts: Vec<_> = stored
            .facts
            .iter()
            .map(|(subject, written)| format!("{}/{}", subject_text(subject), written.0))
            .collect();
        write!(
            line,
            " facts={}={statuses}={}",
            set_text(set),
            facts.join(",")
        )?;
    }
    write!(line, " {} end", outcome_text(&outcome))?;
    Ok(line)
}

fn main() -> Result<(), Failure> {
    let arguments: Vec<_> = env::args().skip(1).collect();
    let [seed, count, path] = arguments.as_slice() else {
        return Err("usage: lean-cases <seed> <count> <file>".into());
    };
    let (seed, count): (u64, u64) = (seed.parse()?, count.parse()?);
    let mut file = BufWriter::new(File::create(path)?);
    for index in 0..count {
        writeln!(file, "{}", case(seed, index)?)?;
    }
    file.flush()?;
    Ok(())
}
