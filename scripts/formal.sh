#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
# Isolate the high-memory bit calculation on clean builds.
lake build Cutoff.ParityRun
lake build
lake env lean verification/Audit.lean | python3 scripts/audit.py
lake env lean --run verification/Replay.lean bits
lake env lean --run verification/Replay.lean rest
