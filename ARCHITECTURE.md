# Architecture

How Sungma-check's parts fit together. The [README](README.md) says what Sungma-check does, and [ROADMAP.md](ROADMAP.md) what comes next.

## Parts

Each part gets a line here: its one job, and what it depends on.

- **Reader ports** (`src/read.rs`, `src/relation.rs`, `src/fact.rs`): the types Check reads, and the [`RelationReader`](docs/relation-reader-assume-guarantee.md) and [`FactReader`](docs/fact-reader-assume-guarantee.md) traits it reads them through. Depends on the bytecode, which a relation holds.
- **[Bytecode](docs/bytecode.md)** (`src/rewrite.rs`): takes a relation's rewrite only when it is well formed, and walks it from the words, one operator at a time. Depends on the reader ports only for the types of names and errors.
- **Testkit** (`src/testkit.rs`, behind the `testkit` feature): both readers in memory, over a history of writes, and a writer of bytecode, for tests. Depends on the reader ports and the bytecode.
- **Fuzz targets** (`fuzz/`, a crate of its own): run the bytecode reader on arbitrary words. Depends on the bytecode.

## Design decisions

- **No panics.** Failures are values, `unsafe` code is forbidden, and lints deny `unwrap`, `expect`, `panic!` and indexing, tests included.
