# Governance

Sungma-check has one maintainer, Mark Lauter ([@marklauter](https://github.com/marklauter)), who makes the project's decisions.

## How decisions are made

- A bug report or a concrete request is an [issue](https://github.com/dzong-labs/sungma-check/issues). A question, or an idea that isn't a request yet, is a [discussion](https://github.com/dzong-labs/sungma-check/discussions).
- A design change is agreed in its issue before code is written, as [CONTRIBUTING.md](CONTRIBUTING.md) asks. The maintainer decides, giving the reasons in the issue.
- Every change reaches `main` through a pull request that passes CI's required checks. The maintainer decides whether it merges.
- [ROADMAP.md](ROADMAP.md) records what is planned for the next year and what is not planned. The maintainer changes it as plans change.

## Roles

- **Maintainer:** Mark Lauter. Reviews and merges pull requests, sets the roadmap, triages issues and discussions, receives and handles vulnerability reports as [SECURITY.md](SECURITY.md) describes, enforces the [code of conduct](CODE_OF_CONDUCT.md), and publishes releases. Owns the dzong-labs organization and holds admin access to the repository.
- **Contributor:** anyone who opens an issue, a discussion or a pull request, following [CONTRIBUTING.md](CONTRIBUTING.md) and the code of conduct.

A contributor with a record of accepted changes can be invited to become a maintainer. With a second maintainer, pull requests will need an approving review from a maintainer other than their author.

## Releasing

The maintainer cuts a release by pushing a version tag signed with `git tag -s`, then reviews and publishes the draft release the [release workflow](.github/workflows/release.yml) creates. [docs/notes/releases.md](docs/notes/releases.md) explains how a release is cut, built and signed, and [SECURITY.md](SECURITY.md#verifying-a-release) says how to verify one.

## Continuity

The project can continue if the maintainer dies, is incapacitated, or stops working on it:

- **No private signing keys.** Nothing the project publishes depends on a key only the maintainer holds. The release workflow signs releases with a short-lived certificate, whoever holds admin access next signs release tags with their own key, and CI needs only the repository.
- **Everything is in the repository.** The docs, CI workflows, roadmap and release history are public on GitHub, under Apache-2.0, so anyone can fork the project and continue it.
