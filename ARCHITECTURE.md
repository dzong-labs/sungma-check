# Architecture

How Sungma-check's parts fit together. The [README](README.md) says what Sungma-check does, and [ROADMAP.md](ROADMAP.md) what comes next.

## Parts

Each part gets a line here: its one job, and what it depends on.

The repository is a Cargo workspace of two crates. `sungma-check`, at the root, is the library, and depends on no other crate. `sungma-check-service`, in `service/`, is the service, and depends on the library.

### The library

- **Reader ports** (`src/read.rs`, `src/relation.rs`, `src/fact.rs`): the types Check reads, and the [`RelationReader`](docs/relation-reader-assume-guarantee.md) and [`FactReader`](docs/fact-reader-assume-guarantee.md) traits it reads them through. Depends on the bytecode, which a relation holds, and the reasons. [Fact rows](docs/specs/fact-rows.md) specifies the bytes a store keeps a fact in.
- **[Bytecode](docs/specs/bytecode.md)** (`src/rewrite.rs`): takes a relation's rewrite, as words or as bytes, only when it is well formed, and walks it from the words, one operator at a time. Depends on the reader ports only for the types of names and errors.
- **Head revision** (`src/head.rs`): asks the store for its head, the latest revision it reports, which a check reads at, and compares the caller's floor with it. It asks through the `HeadReader` trait, whose answer must cover every write acknowledged before it was asked and never be a revision before one it answered earlier (A5 of [the assumptions](docs/check-assume-guarantee.md#assumptions)). It must also be a revision that no later write is stored at or before ([FRA3](docs/fact-reader-assume-guarantee.md#assumptions), [RRA3](docs/relation-reader-assume-guarantee.md#assumptions)). Depends on the reader ports for revisions and errors, and on the reasons.
- **Evaluator** (`src/evaluate.rs`): answers whether a subject is a member of the closure of a subjectset, walking the bytecode depth first on a stack of its own and reading only as it needs to. The limit it takes is on the facts followed in a row. Depends on the reader ports, the reasons, the bytecode, the reads, the terms and the loop solver.
- **Names** (`src/name.rs`): a question's resources, subjectsets and subjects as text, the `NameReader` trait that looks them up, and their conversion to ids. One call takes the names, the resource ids and the identities, each kind looked up in a table of its own, one id for each text in it. The reader answers for all it is asked about, and what it says has no record must be used by nothing at or before the head (A1 of [the assumptions](docs/check-assume-guarantee.md#assumptions)). What it leaves out is bad data. Depends on the reader ports.
- **Reasons** (`src/reason.rs`): what kept a check from a verdict, or had it answer without evaluating, and the text of each. Depends on nothing.
- **Decisions** (`src/decision.rs`): the question, and what a check returns: a decision, with its revision, verdict and reason, or an error, with its reasons and whether to retry. Depends on the reasons, the names, the evaluator and the reader ports.
- **Closures** (`src/closures.rs`): runs one check from start to end, with no transport. `probe` takes a question as text: it takes the head, looks up the names, resource ids and identities, turns the question into ids, creates both readers at the head through a `ReaderFactory`, and has the evaluator answer it. It records nothing ([the service](docs/check-service-assume-guarantee.md) does). `epoch` reads the head and finds the epoch of the relation of a name that is live there. `probe_at` is for playback only, which is troubleshooting and audit: it does what `probe` does at exactly the revision it is given, and neither reads the head nor looks at the floor. Depends on the head revision, the names, the evaluator, the reasons, the decisions and the reader ports.
- **Reads** (`src/reads.rs`): reads each thing once through the two traits, keeps what came back, and answers from whichever read holds the answer when another has failed. Depends on the reader ports and, for the errors it notes, on the evaluator.
- **Terms** (`src/term.rs`): what is left of a rewrite once the certain part is applied, and the facts each member answer rests on, both in flat lists so that no depth of either can overflow the stack. Depends on the reader ports for the types a fact holds.
- **Loop solver** (`src/solve.rs`): gives each subjectset of a loop its value by the [document's bounds](docs/check-assume-guarantee.md#model), visiting a part again only when something it depends on has changed. Depends on the terms.
- **Testkit** (`src/testkit.rs`, behind the `testkit` feature): both readers in memory, over a history of writes, a table each of names, resource ids and identities, a writer of bytecode, and a way to run a future that never waits, for tests. Depends on the reader ports, the bytecode and the names.
- **Comparison with the proofs** (`examples/lean-cases.rs`, `proofs/Compare.lean`, `scripts/compare.sh`): the Rust writes generated cases, each with its outcome, and the [proved Lean evaluator](proofs/README.md#the-rust-evaluator-against-it) is run on every one. Depends on the evaluator, the testkit's writer of bytecode and the proofs.
- **Fuzz targets** (`fuzz/`, a crate of its own, outside the workspace): run the bytecode reader on arbitrary words and bytes. Depends on the bytecode.

### The service

[Its guarantees](docs/check-service-assume-guarantee.md) say what it must do.

- **Eventing** (`service/src/eventing/`): records events of any kind, and depends on nothing of Check. `Event` is an envelope around a `Payload`, which states its own type and schema version. `EventStore` is the trait that records one. `Recorder` makes the envelope, with the next number of its run, and waits for the store to acknowledge the event, for no longer than it is told to. Each recorder names its run with an id of its own, so that two in one process can't be confused. The clock and the ids come in through the `Clock` and `UniqueIds` traits. `JsonLines` is a store that writes each event as one line of JSON, to standard output unless it is given another writer. One thread does the writing, so a writer that is stuck holds up no request past its wait.
- **Request** (`service/src/request.rs`): one request, with its id, when it was received, its trace id, its caller and its question. Depends on the library for the question, and on eventing for the trace id.
- **Filter** (`service/src/filter.rs`): composes the question whether the caller is a checker of the relation asked about, naming that relation's creation by its epoch and giving no floor, and says what its result means for the caller. Depends on the request and the answer.
- **Answer** (`service/src/answer.rs`): what the caller is told: a verdict with its revision, an error with whether to retry, or a refusal. `Answered` holds it with the error a check gave, if one did, and why the event wasn't recorded, if it wasn't, for whoever logs them. Depends on the library for the result it is taken from, and on eventing.
- **Record** (`service/src/record.rs`, `service/src/json.rs`): what a request's event holds, which is the request, the filter's result and the question's, and its JSON. Depends on the request, the filter and eventing.
- **Service** (`service/src/service.rs`): takes a request and gives an answer, with no transport. It asks the library for the epoch of the live relation, then has `probe` answer the filter's question and, for a checker, the caller's as it was sent, floor included. Each of the three reads the head for itself, and the service handles no revision of its own. It has the event recorded before it answers. It shares its recorder with whoever makes it. Depends on the library's closures, the filter, the record, eventing and the answer.

## Design decisions

- **No panics.** Failures are values, `unsafe` code is forbidden, and lints deny `unwrap`, `expect`, `panic!` and indexing, tests included.
