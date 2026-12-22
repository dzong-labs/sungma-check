# Security

A flaw in Sungma-check, its workflows or its releases could put the people who use it at risk. Please report one privately.

## Reporting a vulnerability

Report it through GitHub's private vulnerability reporting: [Report a vulnerability](https://github.com/dzong-labs/sungma-check/security/advisories/new). Only the maintainers see the report.

Don't open a public issue, pull request or discussion for a vulnerability.

A useful report says:

- what an attacker can do, such as read or change something they shouldn't, or change a workflow, a release or the repository's contents;
- the version or commit;
- the steps or a test that reproduces it.

## What happens next

- An answer within 14 days, saying whether we confirm the flaw.
- For a confirmed critical flaw, a fix released within 7 days of confirming it. It comes before all other work.
- For a confirmed flaw rated medium or higher, a fix released within 60 days of the report, usually much sooner.
- A GitHub security advisory and a CVE for each confirmed flaw, published with the fix. The release notes name it: on [GitHub Releases](https://github.com/dzong-labs/sungma-check/releases), and in [CHANGELOG.md](CHANGELOG.md) for 0.1.0.
- Credit in the advisory, unless you'd rather not be named.

Please give us until the fix is released before you disclose the flaw publicly.

## Verifying a release

Each release is built and signed by the [release workflow](.github/workflows/release.yml), never on a developer's machine. A release holds its source, `sungma-check-<version>.tar.gz`, a `git archive` of the tagged commit; any package the workflow also builds, such as a Rust crate; and their `SHA256SUMS`. Each carries a GitHub artifact attestation: a Sigstore signature, made with a short-lived certificate for that workflow, binding the file to the commit and workflow run that built it. There is no long-lived signing key to obtain or trust; the signature is checked against GitHub's public Sigstore trust root.

Use the files attached to the release. The "Source code" links GitHub adds to every release are generated on request and carry no attestation.

With the [GitHub CLI](https://cli.github.com):

```sh
gh attestation verify sungma-check-<version>.tar.gz --repo dzong-labs/sungma-check \
  --signer-workflow dzong-labs/sungma-check/.github/workflows/release.yml
gh attestation verify SHA256SUMS --repo dzong-labs/sungma-check \
  --signer-workflow dzong-labs/sungma-check/.github/workflows/release.yml
sha256sum -c SHA256SUMS
```

Each release also carries the signed provenance itself, `sungma-check.intoto.jsonl`, so the archive can be verified without fetching its attestation from GitHub:

```sh
gh attestation verify sungma-check-<version>.tar.gz --bundle sungma-check.intoto.jsonl \
  --repo dzong-labs/sungma-check --signer-workflow dzong-labs/sungma-check/.github/workflows/release.yml
```

Each fails unless the file was built and signed by this repository's release workflow. That workflow runs only on a `v*` tag, which only repository admins can push, and refuses a tag whose commit isn't on `main`. It never changes a published release. The tag itself is signed by the maintainer, so `git tag -v v<version>` shows who cut the release.

## Supported versions

Sungma-check has no release yet. Before 1.0, only the latest release will get security fixes.

## Scope

In scope: everything in this repository, including its GitHub Actions workflows and scripts, and the releases they build.

Out of scope: flaws in GitHub, or in an action or other dependency that Sungma-check uses as documented. Report those to their own projects. Tell us too if Sungma-check needs a change because of one.
