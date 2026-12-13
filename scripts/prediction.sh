#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
d=problems/08-partition-parity-prediction/predictors
lean --version
python3 "$d/generate.py" 65536 | diff - problems/08-partition-parity-prediction/lean/Prediction/FilterExample.lean
lake build Prediction.PeriodicLoss Prediction.FilterExample
lake env lean -s 131072 "$d/Audit.lean" | python3 "$d/audit.py"
ulimit -s 262144
lake env lean -s 262144 --run "$d/Replay.lean"
