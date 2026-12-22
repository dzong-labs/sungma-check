---
title: A release is a signed tag on main, archived and signed by the release workflow
type: note
summary: The maintainer pushes a signed version tag on a main commit; the release workflow archives the tagged source and builds any package the repository ships, signs each file and their SHA256SUMS with a keyless GitHub artifact attestation, and puts them on a draft release that the maintainer reviews and publishes. A version is signed once and never changed. Binary and image builds come when Sungma-check has code that ships as one.
status: evolving
created: 2026-12-22
---

# A release is a signed tag on main, archived and signed by the release workflow

No release is built on a developer's machine. The maintainer tags a commit on `main`, and `.github/workflows/release.yml` archives, signs and publishes it. A tag ruleset, "release tags", lets only repository admins create, move or delete a `v*` tag, so no other account, token or app can start a release. [GOVERNANCE.md](../../GOVERNANCE.md) assigns the job to the maintainer, and [SECURITY.md](../../SECURITY.md#verifying-a-release) tells users how to verify what ships.

A release is the tagged source, plus any package the workflow builds, such as a Rust crate. The workflow has no binary or container image job. Those come with the first code that ships as one, signed the same way as the archive.

## Cutting a release

1. Pull `main` and tag the commit to release with a signed, annotated tag, then push the tag:

   ```sh
   git switch main && git pull
   git tag -s v0.1.0 -m "Sungma-check 0.1.0"
   git push origin v0.1.0
   ```

2. The release workflow runs on the tag. When it finishes, a draft release holds the release's files and their `SHA256SUMS`, with notes GitHub generated from the merged pull requests.
3. Edit the draft's notes for people who use Sungma-check: what changed, and how to move across any breaking change. Then publish it.

Sungma-check follows [Semantic Versioning](https://semver.org). Before 1.0, a breaking change bumps the minor version, `0.1.0` to `0.2.0`; anything else bumps the patch version.

## What the workflow does

One job, `source`, runs on the tag, with only the permissions it needs. It:

1. Refuses the tag unless its commit is on `main`, and refuses a tag that already has a release, draft or published.
2. Archives the tagged commit with `git archive` as `sungma-check-<version>.tar.gz`, every file under a `sungma-check-<version>/` folder, packages anything else the repository ships, and writes `SHA256SUMS`.
3. Signs each file with a GitHub artifact attestation, and keeps the signed bundle as `sungma-check.intoto.jsonl`.
4. Creates a draft release with the files, `SHA256SUMS` and the bundle.

## How signing works

An artifact attestation is a Sigstore signature over a provenance statement: which repository, workflow, commit and run built the file. The workflow gets a short-lived certificate for its own identity from GitHub's Sigstore instance, signs with it, and discards it. No long-lived signing key exists, so there is none to store, rotate, leak or hand to a successor.

A user checks a file with `gh attestation verify`, pinned to this repository and the release workflow, as SECURITY.md shows. The check fails unless the file was built and signed by `release.yml` in `dzong-labs/sungma-check`.

The tag is signed separately, by the maintainer's own key, so `git tag -v` and GitHub's "Verified" badge show who cut the release. That key signs only the tag, never the artifacts.

## One-time setup

- A signing key for tags. With SSH: `git config --global gpg.format ssh` and `git config --global user.signingkey ~/.ssh/id_ed25519.pub`, and the public key added to GitHub as a signing key.

## If a run fails

A published release is never changed; a fix ships as a new version. A failed run leaves at most a draft and an attestation. If the cause was outside the repository, such as a network error, delete any draft release it left, which is never public, then run the job again. A re-run uses `release.yml` as it is at the tagged commit, so if the cause was in the repository, merge the fix, delete the draft release and the tag, and tag the new commit.

A run that fails after signing but before creating the draft leaves an attestation with no release, so that version's files are signed twice when the job runs again.
