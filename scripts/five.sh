#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
lake build Research Cutoff.Five
lake env lean problems/04-partition-universal-cutoff/AuditFive.lean | python3 -c '
import sys
seen=set()
for line in sys.stdin:
    print(line,end="")
    if " depends on axioms:" in line:
        expected = "[propext, Classical.choice, Quot.sound]" if "no_cutoff_of_dissection" in line else "[propext, Quot.sound]"
        if not line.strip().endswith("depends on axioms: "+expected):
            raise SystemExit("Unexpected axiom dependency")
        seen.add(line.split()[0].strip(chr(39)))
if seen != {"Ordinary.Five."+x for x in "eta19 odd_iff cleared extract odd_of_dissection no_cutoff_of_dissection".split()}:
    raise SystemExit("Missing theorem report")
'
lake env lean --run problems/04-partition-universal-cutoff/ReplayFive.lean
