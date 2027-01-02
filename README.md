# Sungma-check

<!-- Once Sungma-check registers on bestpractices.dev, its badge goes here:
[![OpenSSF Best Practices](https://www.bestpractices.dev/projects/<id>/badge)](https://www.bestpractices.dev/projects/<id>)
-->
[![OpenSSF Scorecard](https://api.scorecard.dev/projects/github.com/dzong-labs/sungma-check/badge)](https://scorecard.dev/viewer/?uri=github.com/dzong-labs/sungma-check)

Sungma's Check library: answers whether a subject is a member of a subjectset

[ROADMAP.md](ROADMAP.md) lists what's planned. To report a bug or propose a change, see [CONTRIBUTING.md](CONTRIBUTING.md); to report a vulnerability, see [SECURITY.md](SECURITY.md). Sungma-check is licensed under [Apache-2.0](LICENSE).

[docs/check-assume-guarantee.md](docs/check-assume-guarantee.md) states what the Check library guarantees and what it assumes, and [docs/check-service-assume-guarantee.md](docs/check-service-assume-guarantee.md) says the same of the Check service, which authorizes the caller and calls the library. Two more documents say it of what the library reads through, [RelationReader](docs/relation-reader-assume-guarantee.md) and [FactReader](docs/fact-reader-assume-guarantee.md). What Write and the store owe those readers is in [sungma-write](https://github.com/dzong-labs/sungma-write/blob/main/docs/write-assume-guarantee.md). [proofs/](proofs/README.md) models its closure and guarantees in Lean. [ARCHITECTURE.md](ARCHITECTURE.md) describes how the parts fit together. [ACCESSIBILITY.md](ACCESSIBILITY.md) says what Sungma-check commits to for people using assistive technology, and how to report a barrier. Release notes are on [GitHub Releases](https://github.com/dzong-labs/sungma-check/releases), and in [CHANGELOG.md](CHANGELOG.md) for 0.1.0.

The repository holds two crates: the library, `sungma-check`, at the root, and the service, `sungma-check-service`, in `service/`. Only the library is a published package.

## Use

`head_revision` gives the revision a check reads at: the head, which is the latest that the store reports, through a `HeadReader`. It takes the oldest revision the caller accepts, if it named one, and gives an error when that is ahead of the head.

`evaluate` takes a `RelationReader` and a `FactReader` created at one revision, a subjectset, a subject and a `DepthLimit`, and gives a `Verdict`: member, with the facts that show it, or not member. When what it read can't settle the answer, it gives an `EvaluationError`, which must never be taken for not member.

`Closures` answers whether a subject is in the closure of a subjectset, with no transport of its own. `probe` takes a `Question`, which holds names, resource ids and identities as text, looks them all up through a `NameReader` in one call once it has read the head, and gives a `Decision`, with the revision, the `Verdict` and the reason if there is one, or a `CheckError`, with the reasons and whether to retry. A question with a namespace or relation name that has no record is not member, with the reason `NotDefined`. One whose names all have records, and whose resource id or identity has none, is not member with no reason. It records nothing, and leaves the caller to [the service](docs/check-service-assume-guarantee.md). `probe_at` is for playback only, which is troubleshooting and audit: it answers a question at exactly the revision it is given, whatever the question's floor, and never reads the head. That revision must be at or before one the head has reached. `epoch` reads the head and gives the epoch of the relation of a name that is live there, or nothing when none is, with the revision. The deployment supplies the `HeadReader`, the `NameReader`, a `ReaderFactory` and the depth limit.

In `sungma-check-service`, `Service` takes a `Request` and gives an `Answer`: member or not member with the revision, a floor ahead of the latest, an error that a retry may clear or one that it won't, or a refusal. The service is made from a `Closures` and a shared `Recorder`. The recorder takes an `EventStore`, a `Clock`, the `UniqueIds`, the `Origin` that its events name, and how long to wait for an event to be recorded. `JsonLines` is an `EventStore` that writes each event to standard output as one line of JSON. `tokens::Validator` checks a caller's or a subject's token against the keys of one issuer. `Service` and `Validator` run on a Tokio runtime with time enabled, and `HttpFetcher` needs I/O enabled too. `tokens::Validator::keep_renewed` renews those keys for as long as it is run. `http::router` serves `POST /check`, `http::health_router` serves [the health endpoints](docs/specs/check-endpoint.md#health), and `settings::Settings` reads the service's [TOML file](docs/specs/check-endpoint.md#settings), with [an example](service/examples/check.toml). The service emits [its logs](docs/specs/check-endpoint.md#logs) as `tracing` events, for the subscriber the process chooses to send to standard error, and `Settings::log_at_start` logs its version and settings.

## Development

[CONTRIBUTING.md](CONTRIBUTING.md) says how to build and test Sungma-check, and what a pull request needs. [docs/notes/releases.md](docs/notes/releases.md) says how a release is cut, built and signed.
