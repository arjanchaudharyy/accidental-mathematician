#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
unset PYTHONOPTIMIZE
python3 results/prime-gaps/Verify-Gaps.py
echo 'Atlas subset DP'
python3 results/path-ratio/verify.py
echo 'Labeled graphs, subset DP'
g++ -std=c++17 -O3 results/path-ratio/all.cpp -o "$work/check"
"$work/check" | tee "$work/counts"
diff -u <(printf '3 4\n4 38\n5 728\n6 26704\n7 1866256\n') "$work/counts"
echo 'Direct permutation enumeration'
python3 results/path-ratio/Check-Layouts.py
python3 results/partitions/check.py
python3 results/universal/check.py
python3 results/no-cutoff/check.py
