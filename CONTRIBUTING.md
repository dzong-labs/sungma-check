# Contributing

Thanks for helping with {{Repo}}. Everyone taking part follows the [code of conduct](CODE_OF_CONDUCT.md).

{{Repo}} has no code yet. The [README](README.md) describes what it will be, and [ROADMAP.md](ROADMAP.md) lists the work in order. Until code lands, contributions are to the design, the docs and the repository's workflows.

## Reporting a bug or asking for a feature

Open a [GitHub issue](https://github.com/dzong-labs/{{repo}}/issues). For a bug, give the version or commit, what you did, what you expected and what happened.

A question about {{Repo}}, or an idea that isn't a concrete request yet, goes to [GitHub Discussions](https://github.com/dzong-labs/{{repo}}/discussions). Issues are for bugs and for work that is agreed or ready to agree on.

A security flaw goes through [SECURITY.md](SECURITY.md) instead, never a public issue.

## Proposing a change

For anything larger than a small fix, open an issue first so we can agree on the design before you write the code.

Then send a pull request against `main`. Each pull request is squashed into one commit, so its title becomes the commit message. Write it in the imperative and say what changes, as the existing history does: "Describe the project in the README".

## What a pull request needs

These checks must pass before a pull request merges:

- Sign-off: every commit is signed off by its author, as [License](#license) describes. The `DCO` check verifies it on every pull request; only Dependabot's own commits, on pull requests it opened, are exempt.
- CodeQL, for the GitHub Actions workflows.

When the first code lands, its pull request adds the checks for its language: formatting, lints with warnings denied, tests, a coverage floor, a dependency audit, and CodeQL for the language. This list grows with them.

Enable the hooks once per clone:

```sh
git config core.hooksPath .githooks
```

The prepare-commit-msg hook signs off each commit, and the commit-msg hook requires a `Fixes #N` line naming the issue the change implements, or `Fixes N/A` when there is none. The `Issue` check holds each pull request's description to the same rule.

## Tests

Tests come with the change, written first where you can. New behaviour gets tests of that behaviour, and a bug fix gets a test that fails without the fix. A pull request that adds functionality without tests won't merge.

## Code and docs

- A change a user can see updates the [README](README.md). Its pull request title becomes its line in the release notes on [GitHub Releases](https://github.com/dzong-labs/{{repo}}/releases), so write the title for a user.
- A new dependency, including a GitHub Action, needs a reason in the pull request. Prefer well-maintained ones with few dependencies of their own. Pin each action to a full commit SHA.
- Never commit a key, a token, a password or other secret, even a test one.
- Cryptography goes through established, published libraries. Don't implement a primitive.

## License

{{Repo}} is licensed under [Apache-2.0](LICENSE). By sending a pull request you agree that your contribution is licensed under the same terms, as section 5 of the license says.

Each commit must be signed off under the [Developer Certificate of Origin](https://developercertificate.org): a `Signed-off-by` line with your name and email certifies that you have the right to submit the change under the project's license. `git commit -s` adds the line, and so does the prepare-commit-msg hook in `.githooks`. A commit without it fails the `DCO` check.
