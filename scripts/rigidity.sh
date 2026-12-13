#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
d=problems/08-partition-parity-prediction/rigidity
test "$(lean --version | cut -d" " -f3 | tr -d ,)" = "4.19.0"
lean --version
lake build Prediction.Density
lake env lean "$d/Audit.lean" | python3 "$d/audit.py"
lake env lean --run "$d/Replay.lean"
