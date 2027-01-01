# Architecture

How Sungma-check's parts fit together. The [README](README.md) says what Sungma-check does, and [ROADMAP.md](ROADMAP.md) what comes next.

## Parts

Each part gets a line here: its one job, and what it depends on.

- **Reader ports** (`src/read.rs`, `src/relation.rs`, `src/fact.rs`): the types Check reads, and the [`RelationReader`](docs/relation-reader-assume-guarantee.md) and [`FactReader`](docs/fact-reader-assume-guarantee.md) traits it reads them through. Depends on the bytecode, which a relation holds, and the reasons. [Fact rows](docs/specs/fact-rows.md) specifies the bytes a store keeps a fact in.
- **[Bytecode](docs/specs/bytecode.md)** (`src/rewrite.rs`): takes a relation's rewrite, as words or as bytes, only when it is well formed, and walks it from the words, one operator at a time. Depends on the reader ports only for the types of names and errors.
- **Head revision** (`src/head.rs`): asks the store for its head, the latest revision it reports, which a check reads at, and compares the caller's floor with it. It asks through the `HeadReader` trait, whose answer must cover every write acknowledged before it was asked (A5 of [the assumptions](docs/check-assume-guarantee.md#assumptions)) and be a revision that no later write is stored at or before ([FRA3](docs/fact-reader-assume-guarantee.md#assumptions), [RRA3](docs/relation-reader-assume-guarantee.md#assumptions)). Depends on the reader ports for revisions and errors, and on the reasons.
- **Evaluator** (`src/evaluate.rs`): answers whether a subject is a member of the closure of a subjectset, walking the bytecode depth first on a stack of its own and reading only as it needs to. The limit it takes is on the facts followed in a row. Depends on the reader ports, the reasons, the bytecode, the reads, the terms and the loop solver.
- **Names** (`src/name.rs`): a question's resources, subjectsets and subjects as text, the `NameReader` trait that looks them up, and their conversion to ids. One call takes the names, the resource ids and the identities, each kind looked up in a table of its own, one id for each text in it. The reader answers for all it is asked about, and what it says has no record must be used by nothing at or before the head (A1 of [the assumptions](docs/check-assume-guarantee.md#assumptions)). What it leaves out is bad data. Depends on the reader ports.
- **Reasons** (`src/reason.rs`): what kept a check from a verdict, or had it answer without evaluating, and the text of each. Depends on nothing.
- **Decisions** (`src/decision.rs`): the question, and what a check returns: a decision, with its revision, verdict and reason, or an error, with its reasons and whether to retry. Depends on the reasons, the names, the evaluator and the reader ports.
- **Closures** (`src/closures.rs`): runs one check from start to end, with no transport. `probe` takes a question as text: it takes the head, looks up the names, resource ids and identities, turns the question into ids, creates both readers at the head through a `ReaderFactory`, and has the evaluator answer it. It records nothing ([the service](docs/check-service-assume-guarantee.md) does). `probe_at` is given the head instead of reading it. Depends on the head revision, the names, the evaluator, the reasons, the decisions and the reader ports.
- **Reads** (`src/reads.rs`): reads each thing once through the two traits, keeps what came back, and answers from whichever read holds the answer when another has failed. Depends on the reader ports and, for the errors it notes, on the evaluator.
- **Terms** (`src/term.rs`): what is left of a rewrite once the certain part is applied, and the facts each member answer rests on, both in flat lists so that no depth of either can overflow the stack. Depends on the reader ports for the types a fact holds.
- **Loop solver** (`src/solve.rs`): gives each subjectset of a loop its value by the [document's bounds](docs/check-assume-guarantee.md#model), visiting a part again only when something it depends on has changed. Depends on the terms.
- **Testkit** (`src/testkit.rs`, behind the `testkit` feature): both readers in memory, over a history of writes, a table each of names, resource ids and identities, a writer of bytecode, and a way to run a future that never waits, for tests. Depends on the reader ports, the bytecode and the names.
- **Comparison with the proofs** (`examples/lean-cases.rs`, `proofs/Compare.lean`, `scripts/compare.sh`): the Rust writes generated cases, each with its outcome, and the [proved Lean evaluator](proofs/README.md#the-rust-evaluator-against-it) is run on every one. Depends on the evaluator, the testkit's writer of bytecode and the proofs.
- **Fuzz targets** (`fuzz/`, a crate of its own): run the bytecode reader on arbitrary words and bytes. Depends on the bytecode.

## Design decisions

- **No panics.** Failures are values, `unsafe` code is forbidden, and lints deny `unwrap`, `expect`, `panic!` and indexing, tests included.
