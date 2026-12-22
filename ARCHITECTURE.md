# Architecture

How Sungma-check's parts fit together. The [README](README.md) says what Sungma-check does, and [ROADMAP.md](ROADMAP.md) what comes next.

## Parts

None yet. Each part gets a line here as it lands: its one job, and what it depends on.

## Design decisions

- **No panics.** Failures are values, `unsafe` code is forbidden, and lints deny `unwrap`, `expect`, `panic!` and indexing, tests included.
