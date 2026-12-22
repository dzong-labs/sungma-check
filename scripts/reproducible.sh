#!/usr/bin/env bash
# Packages the crate twice, with scripts/package.sh, from two clones of
# HEAD in different directories, and fails unless the two packages are
# identical bit for bit.
#
#   scripts/reproducible.sh
set -euo pipefail

repo="$(cd "$(dirname "$0")/.." && pwd)"
commit="$(git -C "$repo" rev-parse HEAD)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

for copy in a b; do
  dir="$work/$copy"
  # A clone, not an archive: cargo records the commit in the package, and
  # finds it only in a Git checkout.
  git clone --quiet --shared --no-checkout "$repo" "$dir"
  git -C "$dir" checkout --quiet --detach "$commit"
  "$dir/scripts/package.sh"
  sha256sum "$dir"/target/package/*.crate
done

a=("$work"/a/target/package/*.crate)
b=("$work"/b/target/package/*.crate)
if cmp "${a[0]}" "${b[0]}"; then
  echo "the two packages are identical"
else
  echo "the two packages differ" >&2
  exit 1
fi
