#!/usr/bin/env bash
# Check the single-file Lean proofs of problems 05 and 06 and the problem 07
# HighEnergy file. Each axiom report overwrites its committed log.
set -euo pipefail
cd "$(dirname "$0")/.."
P5=problems/05-partition-parity-dyadic
P6=problems/06-partition-parity-mod-eight
P7=problems/07-parkin-shanks-conjecture
lean --version
lean $P5/lean/Mismatch.lean | tee $P5/logs/mismatch-lean.txt
lean $P6/lean/ParityFour.lean | tee $P6/logs/lean-four.txt
lean $P6/lean/ParityEight.lean | tee $P6/logs/lean-eight.txt
lake build ParkinShanks.ParkinShanks
lake env lean $P7/contraction/HighEnergy.lean | tee $P7/contraction/lean.txt
