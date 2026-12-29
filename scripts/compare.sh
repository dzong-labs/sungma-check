#!/usr/bin/env bash
# Runs the Rust evaluator and the proved Lean one on the same generated cases,
# and fails on any disagreement. Needs cargo and lake.
#
#   scripts/compare.sh [seed] [count]
#
# A seed and count give the same cases every time.
set -euo pipefail

seed="${1:-1}"
count="${2:-50000}"
cd "$(dirname "$0")/.."
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

echo "seed $seed, $count cases"
cargo run --release --locked --quiet --example lean-cases -- "$seed" "$count" "$work/cases"

# lake is a Windows program under Git Bash, and needs the path as it knows it.
cases="$(cygpath -w "$work/cases" 2> /dev/null || echo "$work/cases")"
cd proofs
lake build --wfail compare
if ! lake exe compare "$cases" "$count"; then
  echo "To run the Rust on these cases again: scripts/compare.sh $seed $count" >&2
  exit 1
fi
