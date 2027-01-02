#![allow(dead_code)]

use std::{
    error::Error,
    num::NonZeroU32,
    sync::{
        Arc, Mutex, MutexGuard, PoisonError,
        atomic::{AtomicU64, AtomicUsize, Ordering},
    },
    time::Duration,
};

use axum::{
    body::Body,
    http::{self, Request as HttpRequest, header},
};
use serde_json::{Value, json};
use sungma_check::{
    Answers, Asked, Bytecode, CheckError, Closures, Decision, DepthLimit, Fact, FactReader,
    HeadReader, Identity, IdentityId, Name, NameId, NameReader, NamedResource, NamedSubject,
    NamedSubjectset, NamespaceId, Question, ReadError, ReaderFactory, Reason, Relation, RelationId,
    RelationReader, Resource, ResourceId, ResourceName, Revision, Subject, Subjectset, Verdict,
    testkit::{Expr, History, MemoryNames, MemoryReader, down, hash},
};
use sungma_check_service::{
    Caller, Checked, ClientId, Clock, Filtered, Refusals, RefusedRequest, Request, RequestId,
    RequestRecord, Service,
    eventing::{
        Event, EventStore, Origin, Payload, ReachableStore, Recorder, Source, TraceId, TraceIds,
        UniqueIds, Unrecorded,
    },
    origin,
    settings::Refused,
};
use time::OffsetDateTime;
use tokio::task::yield_now;

pub type TestResult = Result<(), Box<dyn Error>>;

pub const WAIT: Duration = Duration::from_secs(1);

pub fn held<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

pub fn resource(namespace: &str, id: &str) -> Resource {
    Resource {
        namespace: NamespaceId(hash(namespace)),
        id: ResourceId(u64::from(hash(id))),
    }
}

pub fn set(namespace: &str, id: &str, relation: &str) -> Subjectset {
    Subjectset {
        resource: resource(namespace, id),
        relation: NameId(hash(relation)),
    }
}

pub fn identity(name: &str) -> Subject {
    Subject::Identity(IdentityId(hash(name)))
}

pub fn fact(set: Subjectset, subject: Subject) -> Fact {
    Fact { set, subject }
}

pub fn checkers(resource: &str) -> Subjectset {
    set("sungma.check", resource, "checker")
}

pub fn excluded(resource: &str) -> Subjectset {
    set("sungma.check", resource, "excluded")
}

fn relation_id(namespace: &str, relation: &str) -> RelationId {
    RelationId {
        namespace: NamespaceId(hash(namespace)),
        name: NameId(hash(relation)),
    }
}

type Reads = Arc<Mutex<Vec<&'static str>>>;

#[derive(Clone)]
pub struct Head {
    heads: Vec<Result<Revision, ReadError>>,
    asked: Arc<AtomicUsize>,
    reads: Reads,
}

impl HeadReader for Head {
    async fn head(&self) -> Result<Revision, ReadError> {
        yield_now().await;
        held(&self.reads).push("head");
        let asked = self.asked.fetch_add(1, Ordering::Relaxed);
        let head = self.heads.get(asked).or(self.heads.last());
        head.cloned().unwrap_or_else(|| Err(down()))
    }
}

#[derive(Clone)]
pub struct Names {
    table: MemoryNames,
    reads: Reads,
}

impl NameReader for Names {
    async fn ids(&self, asked: &Asked) -> Result<Answers, ReadError> {
        yield_now().await;
        held(&self.reads).push("names");
        self.table.ids(asked).await
    }
}

pub struct View {
    held: MemoryReader,
    reads: Reads,
}

impl RelationReader for View {
    async fn relation(&self, id: RelationId) -> Result<Option<Relation>, ReadError> {
        held(&self.reads).push("relation");
        self.held.relation(id).await
    }
}

impl FactReader for View {
    async fn subjects(&self, set: &Subjectset) -> Result<Vec<(Subject, Revision)>, ReadError> {
        held(&self.reads).push("facts");
        self.held.subjects(set).await
    }

    async fn subjectsets(
        &self,
        set: &Subjectset,
    ) -> Result<Vec<(Subjectset, Revision)>, ReadError> {
        held(&self.reads).push("facts");
        self.held.subjectsets(set).await
    }

    async fn written(
        &self,
        set: &Subjectset,
        subject: &Subject,
    ) -> Result<Option<Revision>, ReadError> {
        held(&self.reads).push("facts");
        self.held.written(set, subject).await
    }
}

#[derive(Clone)]
pub struct World {
    pub table: MemoryNames,
    pub history: History,
    pub heads: Vec<Result<Revision, ReadError>>,
    pub fact_errors: Vec<(Subjectset, ReadError)>,
    pub relation_errors: Vec<(RelationId, ReadError)>,
    pub reads: Reads,
}

impl ReaderFactory for World {
    type Relations = View;
    type Facts = View;

    fn readers(&self, revision: Revision) -> (View, View) {
        let mut read = MemoryReader::new(&self.history, revision);
        for (set, error) in &self.fact_errors {
            read = read.fail_facts(set, error.clone());
        }
        for (id, error) in &self.relation_errors {
            read = read.fail_relation(*id, error.clone());
        }
        let view = || View {
            held: read.clone(),
            reads: Arc::clone(&self.reads),
        };
        (view(), view())
    }
}

impl World {
    pub fn new(head: u64) -> Result<Self, ReadError> {
        let of_parent = Expr::FactTo {
            factset: NameId(hash("parent")),
            name: NameId(hash("checker")),
        };
        let checker = Expr::Exclusion(
            Box::new(Expr::Union(vec![Expr::This, of_parent])),
            Box::new(Expr::Computed(NameId(hash("excluded")))),
        );
        let world = Self {
            table: MemoryNames::default(),
            history: History::default(),
            heads: vec![Ok(Revision(head))],
            fact_errors: Vec::new(),
            relation_errors: Vec::new(),
            reads: Reads::default(),
        };
        world
            .names(&["sungma.check", "checker", "excluded", "parent"])
            .declare_as(1, "sungma.check", "parent", &Expr::This)?
            .declare_as(1, "sungma.check", "excluded", &Expr::This)?
            .declare_as(1, "sungma.check", "checker", &checker)
    }

    pub fn names(mut self, names: &[&str]) -> Self {
        for name in names {
            self.table = self.table.record(name, NameId(hash(name)));
        }
        self
    }

    pub fn resources(mut self, resources: &[&str]) -> Self {
        for id in resources {
            self.table = self
                .table
                .record_resource(id, ResourceId(u64::from(hash(id))));
        }
        self
    }

    pub fn identities(mut self, identities: &[&str]) -> Self {
        for name in identities {
            self.table = self.table.record_identity(name, IdentityId(hash(name)));
        }
        self
    }

    fn declare_as(
        mut self,
        at: u64,
        namespace: &str,
        relation: &str,
        rewrite: &Expr,
    ) -> Result<Self, ReadError> {
        let id = relation_id(namespace, relation);
        let rewrite = Bytecode::new(rewrite.words())?;
        self.history = self.history.declare(Revision(at), id, rewrite);
        Ok(self)
    }

    pub fn declare(self, at: u64, namespace: &str, relation: &str) -> Result<Self, ReadError> {
        let of_relation = format!("{namespace}/{relation}@{at}");
        let of_namespace = format!("{namespace}@1");
        let parent = |id: &str| set("sungma.check", id, "parent");
        let up = |id: &str| Subject::ResourceMember(resource("sungma.check", id));
        Ok(self
            .names(&[namespace, relation])
            .resources(&[&of_relation, &of_namespace])
            .declare_as(at, namespace, relation, &Expr::This)?
            .write(at, parent(&of_relation), up(&of_namespace)))
    }

    pub fn retire_relation(mut self, at: u64, namespace: &str, relation: &str) -> Self {
        let id = relation_id(namespace, relation);
        self.history = self.history.retire_relation(Revision(at), id);
        self
    }

    pub fn write(mut self, at: u64, set: Subjectset, subject: Subject) -> Self {
        self.history = self.history.write(Revision(at), &set, &subject);
        self
    }

    pub fn retire(mut self, at: u64, set: Subjectset, subject: Subject) -> Self {
        self.history = self.history.retire(Revision(at), &set, &subject);
        self
    }

    pub fn at(&self, head: u64) -> Self {
        self.with_head(Ok(Revision(head)))
    }

    pub fn with_head(&self, head: Result<Revision, ReadError>) -> Self {
        self.with_heads(vec![head])
    }

    pub fn with_heads(&self, heads: Vec<Result<Revision, ReadError>>) -> Self {
        Self {
            heads,
            reads: Reads::default(),
            ..self.clone()
        }
    }

    pub fn fail_facts(mut self, set: Subjectset, error: ReadError) -> Self {
        self.fact_errors.push((set, error));
        self
    }

    pub fn fail_relation(mut self, namespace: &str, relation: &str, error: ReadError) -> Self {
        self.relation_errors
            .push((relation_id(namespace, relation), error));
        self
    }

    pub fn reads(&self) -> Vec<&'static str> {
        held(&self.reads).clone()
    }

    pub fn serve<E>(&self, store: E) -> Started<E>
    where
        E: EventStore<RequestRecord> + Sync,
    {
        self.serve_with(Arc::new(recorder(store)))
    }

    pub fn serve_with<E, C, I>(
        &self,
        recorder: Arc<Recorder<E, C, I>>,
    ) -> Service<Head, Names, Self, E, C, I>
    where
        E: EventStore<RequestRecord> + Sync,
        C: Clock + Sync,
        I: UniqueIds + Sync,
    {
        Service::new(self.closures(), recorder)
    }

    pub fn closures(&self) -> Closures<Head, Names, Self> {
        let head = Head {
            heads: self.heads.clone(),
            asked: Arc::default(),
            reads: Arc::clone(&self.reads),
        };
        let names = Names {
            table: self.table.clone(),
            reads: Arc::clone(&self.reads),
        };
        Closures::new(head, names, self.clone(), DepthLimit(100))
    }
}

pub fn world() -> Result<World, ReadError> {
    Ok(World::new(10)?
        .declare(1, "invoice", "viewer")?
        .declare(1, "invoice", "payer")?
        .declare(1, "file", "viewer")?
        .resources(&["7", "x"])
        .identities(&["billing", "bob", "alice", "mallory"]))
}

pub fn files() -> Result<World, ReadError> {
    Ok(billing_checks()?.write(3, set("file", "x", "viewer"), identity("bob")))
}

pub fn billing_checks() -> Result<World, ReadError> {
    Ok(world()?.write(2, checkers("file/viewer@1"), identity("billing")))
}

pub fn about_bob() -> Question {
    question("file", "x", "viewer", "bob")
}

pub fn checked(result: Checked) -> Filtered {
    Filtered::Checked {
        epoch: Revision(1),
        result,
    }
}

pub fn error(revision: Option<u64>, reason: Reason) -> CheckError {
    CheckError {
        revision: revision.map(Revision),
        reasons: vec![reason],
    }
}

pub fn node_1() -> Origin {
    origin("node-1".into(), "process-1".into())
}

pub fn source() -> Source {
    Source {
        origin: node_1(),
        run: "id-1".into(),
    }
}

pub type Recording<E> = Recorder<E, Ticks, Numbered>;

pub fn recorder<E>(store: E) -> Recording<E> {
    Recorder::new(store, Ticks::default(), Numbered::default(), node_1(), WAIT)
}

pub fn not_member(revision: u64) -> Decision {
    Decision {
        revision: Revision(revision),
        verdict: Verdict::NotMember,
        reason: None,
    }
}

pub type Started<E> = Service<Head, Names, World, E, Ticks, Numbered>;

#[derive(Default)]
pub struct Ticks(AtomicU64);

impl Clock for Ticks {
    fn now(&self) -> OffsetDateTime {
        received_at() + Duration::from_secs(self.0.fetch_add(1, Ordering::Relaxed) + 1)
    }
}

#[derive(Default)]
pub struct Ids(AtomicU64);

impl UniqueIds for Ids {
    fn next(&self) -> String {
        format!("sungma-{}", self.0.fetch_add(1, Ordering::Relaxed) + 1)
    }
}

pub fn body_of(set: &str, subject_token: &str) -> Value {
    json!({ "set": set, "subject_token": subject_token })
}

pub fn post(
    authorization: Option<&str>,
    body: impl Into<Body>,
) -> Result<HttpRequest<Body>, http::Error> {
    let mut request = HttpRequest::post("/check").header(header::CONTENT_TYPE, "application/json");
    if let Some(token) = authorization {
        request = request.header(header::AUTHORIZATION, format!("Bearer {token}"));
    }
    request.body(body.into())
}

#[derive(Clone, Default)]
pub struct Numbered(Arc<AtomicU64>);

impl UniqueIds for Numbered {
    fn next(&self) -> String {
        format!("id-{}", self.0.fetch_add(1, Ordering::Relaxed) + 1)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    Records,
    Fails,
    NeverAnswers,
    RecordsAndNeverAnswers,
    Panics,
}

#[derive(Clone)]
pub struct FakeEvents<P = RequestRecord> {
    pub mode: Mode,
    kept: Arc<Mutex<Vec<Event<P>>>>,
}

impl<P> Default for FakeEvents<P> {
    fn default() -> Self {
        Self::new(Mode::Records)
    }
}

impl<P> FakeEvents<P> {
    pub fn new(mode: Mode) -> Self {
        Self {
            mode,
            kept: Arc::default(),
        }
    }

    pub fn kept(&self) -> Vec<Event<P>>
    where
        P: Clone,
    {
        held(&self.kept).clone()
    }
}

impl<P: Clone + Send + Sync> EventStore<P> for FakeEvents<P> {
    async fn record(&self, event: &Event<P>) -> Result<(), Unrecorded> {
        if matches!(self.mode, Mode::Records | Mode::RecordsAndNeverAnswers) {
            held(&self.kept).push(event.clone());
        }
        answered(self.mode).await
    }
}

pub fn received_at() -> OffsetDateTime {
    OffsetDateTime::UNIX_EPOCH + Duration::from_secs(1_798_761_600)
}

pub fn question(namespace: &str, id: &str, relation: &str, subject: &str) -> Question {
    Question {
        set: NamedSubjectset {
            resource: NamedResource {
                namespace: Name::new(namespace),
                id: ResourceName::new(id),
            },
            relation: Name::new(relation),
        },
        subject: NamedSubject::Identity(Identity::new(subject)),
        floor: None,
    }
}

pub fn request(caller: &str, question: Question) -> Request {
    Request {
        id: RequestId("request-1".into()),
        received_at: received_at(),
        trace_id: TraceId(0x4bf9_2f35_77b3_4da6_a3ce_929d_0e0e_4736),
        caller: Caller {
            identity: Identity::new(caller),
            client_id: ClientId(format!("{caller}-client")),
        },
        question,
    }
}

pub const NEW_TRACE: TraceId = TraceId(7);

pub struct Fixed;

impl TraceIds for Fixed {
    fn next(&self) -> TraceId {
        NEW_TRACE
    }
}

#[derive(Clone)]
pub struct Panics;

impl EventStore<RefusedRequest> for FakeEvents {
    async fn record(&self, _: &Event<RefusedRequest>) -> Result<(), Unrecorded> {
        answered(self.mode).await
    }
}

impl EventStore<RefusedRequest> for Panics {
    async fn record(&self, _: &Event<RefusedRequest>) -> Result<(), Unrecorded> {
        yield_now().await;
        assert!(self.works(), "sent-caller");
        Ok(())
    }
}

#[derive(Clone)]
pub struct Captured {
    mode: Arc<Mutex<Mode>>,
    kept: Arc<Mutex<Vec<Value>>>,
    asked: Arc<AtomicUsize>,
}

impl Default for Captured {
    fn default() -> Self {
        Self {
            mode: Arc::new(Mutex::new(Mode::Records)),
            kept: Arc::default(),
            asked: Arc::default(),
        }
    }
}

impl Captured {
    pub fn set(&self, mode: Mode) {
        *held(&self.mode) = mode;
    }

    pub fn kept(&self) -> Vec<Value> {
        held(&self.kept).clone()
    }

    pub fn take(&self) -> Vec<Value> {
        std::mem::take(&mut *held(&self.kept))
    }

    pub fn asked(&self) -> usize {
        self.asked.load(Ordering::Relaxed)
    }
}

impl<P: Payload + Send + Sync> EventStore<P> for Captured {
    async fn record(&self, event: &Event<P>) -> Result<(), Unrecorded> {
        self.asked.fetch_add(1, Ordering::Relaxed);
        let mode = *held(&self.mode);
        if matches!(mode, Mode::Records | Mode::RecordsAndNeverAnswers) {
            let written =
                serde_json::to_value(event).map_err(|error| Unrecorded(error.to_string()))?;
            held(&self.kept).push(written);
        }
        answered(mode).await
    }
}

async fn answered(mode: Mode) -> Result<(), Unrecorded> {
    yield_now().await;
    match mode {
        Mode::Records => Ok(()),
        Mode::Fails => Err(Unrecorded("down".into())),
        Mode::NeverAnswers | Mode::RecordsAndNeverAnswers => std::future::pending().await,
        Mode::Panics => {
            assert!(Panics.works(), "sent-event");
            Ok(())
        }
    }
}

pub fn refusals_over<C>(
    recorder_clock: C,
    clock: C,
    ids: Numbered,
    addresses: u32,
) -> (Captured, Arc<Refusals<Captured, C, Numbered, Fixed>>)
where
    C: Clock + Send + Sync + 'static,
{
    let events = Captured::default();
    let recorder = Recorder::new(events.clone(), recorder_clock, ids, node_1(), WAIT);
    let settings = Refused {
        count_interval: Duration::from_secs(60),
        addresses: NonZeroU32::new(addresses).unwrap_or(NonZeroU32::MIN),
    };
    let refusals = Refusals::new(recorder, clock, Fixed, settings);
    (events, Arc::new(refusals))
}

pub fn refusals() -> Arc<Refusals<Captured, Ticks, Numbered, Fixed>> {
    refusals_over(
        Ticks::default(),
        Ticks::default(),
        Numbered::default(),
        1000,
    )
    .1
}

impl Panics {
    fn works(&self) -> bool {
        false
    }
}

impl EventStore<RequestRecord> for Panics {
    async fn record(&self, _: &Event<RequestRecord>) -> Result<(), Unrecorded> {
        yield_now().await;
        assert!(self.works(), "sent-caller");
        Ok(())
    }
}

#[derive(Clone, Default)]
pub enum State {
    #[default]
    Up,
    Fails(ReadError),
    Silent,
}

#[derive(Clone, Default)]
pub struct Dependency {
    state: Arc<Mutex<State>>,
    asked: Arc<AtomicUsize>,
}

impl Dependency {
    pub fn set(&self, state: State) {
        *held(&self.state) = state;
    }

    pub fn asked(&self) -> usize {
        self.asked.load(Ordering::Relaxed)
    }

    async fn answer(&self) -> Result<(), ReadError> {
        self.asked.fetch_add(1, Ordering::Relaxed);
        let state = held(&self.state).clone();
        match state {
            State::Up => Ok(()),
            State::Fails(error) => Err(error),
            State::Silent => std::future::pending().await,
        }
    }
}

impl HeadReader for Dependency {
    async fn head(&self) -> Result<Revision, ReadError> {
        self.answer().await.map(|()| Revision(10))
    }
}

impl ReachableStore for Dependency {
    async fn reach(&self) -> Result<(), Unrecorded> {
        let reached = self.answer().await;
        reached.map_err(|_| Unrecorded("down".into()))
    }
}
