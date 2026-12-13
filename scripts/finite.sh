#!/usr/bin/env bash
# Rerun every computational check and rewrite each problem's logs/ folder.
# CI then runs `git diff --exit-code` to prove the committed logs reproduce.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
unset PYTHONOPTIMIZE
P1=problems/01-path-ratio-conjecture
P2=problems/02-prime-gap-factor-bound
P3=problems/03-partition-five-term-test
P4=problems/04-partition-universal-cutoff

python3 $P2/checks/Verify-Gaps.py | tee $P2/logs/counterexamples.txt

{
  echo 'Atlas subset DP'
  python3 $P1/checks/verify.py
  echo 'Labeled graphs, subset DP'
  g++ -std=c++17 -O3 $P1/checks/all.cpp -o "$work/check"
  "$work/check" | tee "$work/counts"
  diff -u <(printf '3 4\n4 38\n5 728\n6 26704\n7 1866256\n') "$work/counts" >&2
  echo 'Direct permutation enumeration'
  python3 $P1/checks/Check-Layouts.py
} | tee $P1/logs/finite-checks.txt

python3 $P3/checks/check.py | tee $P3/logs/check.txt
python3 $P4/checks/lower-bound-check.py | tee $P4/logs/lower-bound-check.txt
python3 $P4/checks/no-cutoff-check.py | tee $P4/logs/no-cutoff-check.txt
