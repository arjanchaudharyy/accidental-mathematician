#!/usr/bin/env bash
# Generate every single-file Lean export and compile each one with plain Lean.
# Only Std is needed. The problem 04 export is also committed, so diff it.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
lean --version
python3 scripts/standalone.py | diff -u problems/04-partition-universal-cutoff/NoCutoff-standalone.lean -
ulimit -s 262144 2>/dev/null || ulimit -s unlimited 2>/dev/null || true
for s in standalone parkin_standalone witness_standalone rate_standalone predictor_standalone \
         threshold_standalone sections_standalone rigidity_standalone; do
  python3 scripts/$s.py > "$work/$s.lean"
  echo "== $s ($(wc -l < "$work/$s.lean") lines)"
  lean -s 131072 "$work/$s.lean"
done
