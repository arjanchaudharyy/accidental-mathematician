#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
d=problems/08-partition-parity-prediction/uniform-bound
lean --version
lake build Prediction.UniformPrediction Prediction.HeckeSupport Prediction.SieveBound
lake env lean "$d/Audit.lean" | python3 "$d/audit.py"
lake env lean --run "$d/Replay.lean"
