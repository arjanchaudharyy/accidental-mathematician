#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
lake build Research ParkinShanks.Witness
lake env lean problems/07-parkin-shanks-conjecture/witness/Audit.lean | python3 -c '
import sys
seen=set()
for line in sys.stdin:
    print(line,end="")
    if " depends on axioms:" in line:
        if not line.strip().endswith(("[propext, Quot.sound]", "[propext, Classical.choice, Quot.sound]", "[propext]", "[Quot.sound]")):
            raise SystemExit("Unexpected axiom dependency")
    if " depends on axioms:" in line or " does not depend on any axioms" in line:
        seen.add(line.split()[0].strip(chr(39)))
if seen != {"ParkinShanks.Witness."+x for x in "encoding inverse_bits inverse correct small counterexamples first no_uniform_small omitted_failure dyadic_if remove_start growth_ceiling".split()}:
    raise SystemExit("Missing theorem report")
'
lake env lean --run problems/07-parkin-shanks-conjecture/witness/Replay.lean
