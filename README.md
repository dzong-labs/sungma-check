# Sungma-check

<!-- Once Sungma-check registers on bestpractices.dev, its badge goes here:
[![OpenSSF Best Practices](https://www.bestpractices.dev/projects/<id>/badge)](https://www.bestpractices.dev/projects/<id>)
-->
[![OpenSSF Scorecard](https://api.scorecard.dev/projects/github.com/dzong-labs/sungma-check/badge)](https://scorecard.dev/viewer/?uri=github.com/dzong-labs/sungma-check)

Sungma's Check library: answers whether a subject is a member of a subjectset

[ROADMAP.md](ROADMAP.md) lists what's planned. To report a bug or propose a change, see [CONTRIBUTING.md](CONTRIBUTING.md); to report a vulnerability, see [SECURITY.md](SECURITY.md). Sungma-check is licensed under [Apache-2.0](LICENSE).

[docs/check-assume-guarantee.md](docs/check-assume-guarantee.md) states what the Check library guarantees and what it assumes, and [docs/check-service-assume-guarantee.md](docs/check-service-assume-guarantee.md) says the same of the Check service, which authorizes the caller and calls the library. Two more documents say it of what the library reads through, [RelationReader](docs/relation-reader-assume-guarantee.md) and [FactReader](docs/fact-reader-assume-guarantee.md). What Write and the store owe those readers is in [sungma-write](https://github.com/dzong-labs/sungma-write/blob/main/docs/write-assume-guarantee.md). [proofs/](proofs/README.md) models its closure and guarantees in Lean. [ARCHITECTURE.md](ARCHITECTURE.md) describes how the parts fit together. [ACCESSIBILITY.md](ACCESSIBILITY.md) says what Sungma-check commits to for people using assistive technology, and how to report a barrier. Release notes are on [GitHub Releases](https://github.com/dzong-labs/sungma-check/releases), and in [CHANGELOG.md](CHANGELOG.md) for 0.1.0.

## Use

`head_revision` gives the revision a check reads at: the head, which is the latest that the store reports, through a `HeadReader`. It takes the oldest revision the caller accepts, if it named one, and gives an error when that is ahead of the head.

`evaluate` takes a `RelationReader` and a `FactReader` created at one revision, a subjectset, a subject and a `DepthLimit`, and gives a `Verdict`: member, with the facts that show it, or not member. When what it read can't settle the answer, it gives an `EvaluationError`, which must never be taken for not member.

`Closures` answers whether a subject is in the closure of a subjectset, with no transport of its own. `probe` takes the caller's identity and a `Question`, which holds names, resource ids and identities as text, looks them all up through a `NameReader` in one call once it has read the head, and gives a `CheckResult`: member or not member with its revision, or an error that says whether to retry. A question with a namespace or relation name that has no record is not member, with the reason `NotDefined`. One whose names all have records, and whose resource id or identity has none, is not member with no reason. A verdict is returned only once its `Event` is recorded in an `EventStore`. When it can't be, the result is an error that says to retry. The event holds the caller as who asked. `probe_at` does the same with a head the service has read already, so that several checks for one request can share it. It takes what the read gave, a failure included. The head must be one read for that request, never kept from an earlier one. The service authorizes the caller before it asks the caller's question. The deployment supplies the `HeadReader`, the `NameReader`, a `ReaderFactory`, the event store, the event ids, the process's id and the depth limit. Each `Closures` counts its own events from zero, so each needs a process id that no other has had, one from before a restart included.

## Development

[CONTRIBUTING.md](CONTRIBUTING.md) says how to build and test Sungma-check, and what a pull request needs. [docs/notes/releases.md](docs/notes/releases.md) says how a release is cut, built and signed.
