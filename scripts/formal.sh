#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
# Isolate the high-memory bit calculation on clean builds.
lake build Research.ParityRun
lake build
lake env lean Audit.lean | python3 scripts/audit.py
lake env lean --run Replay.lean bits
lake env lean --run Replay.lean rest
