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
P5=problems/05-partition-parity-dyadic
P6=problems/06-partition-parity-mod-eight
P7=problems/07-parkin-shanks-conjecture
P8=problems/08-partition-parity-prediction

python3 $P4/checks/dissection.py | tee $P4/logs/dissection.txt
python3 $P5/certificate/seeds.py | tee $P5/certificate/summary.txt
python3 $P6/checks/check.py | tee $P6/logs/test.txt
python3 $P7/checks/energy.py | tee $P7/logs/energy.txt
python3 $P7/checks/two_steps.py | tee $P7/logs/two-steps.txt
python3 $P7/contraction/audit.py | tee $P7/contraction/audit.txt
python3 $P7/contraction/periodic.py | tee $P7/contraction/periodic.txt
python3 $P7/extended/verify.py | tee $P7/extended/audit.txt
python3 $P7/witness/small.py | tee $P7/logs/first-failures-small.txt
python3 $P8/predictors/experiment.py | tee $P8/predictors/experiment.txt
python3 $P8/uniform-bound/check_threshold.py | tee $P8/logs/uniform-bound-threshold.txt
python3 $P8/threshold/check.py | tee $P8/logs/optimal-check.txt
python3 $P8/threshold/direct.py | tee $P8/logs/direct-check.txt
python3 $P8/sections/stress.py | tee $P8/logs/sections-stress.txt
python3 $P8/rigidity/independent.py | tee $P8/rigidity/finite.txt
python3 $P8/rigidity/Two-Error-Sweep.py | tee $P8/rigidity/two-error-sweep.txt
