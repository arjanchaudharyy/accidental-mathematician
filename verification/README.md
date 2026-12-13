# Verification

These files check all Lean proofs in the repository at once. `scripts/formal.sh` runs them in this order.

1. `lake build` builds the libraries `PathRatio`, `FiveTerm` and `Cutoff`, one for each problem folder.
2. [Audit.lean](Audit.lean) prints the axioms of 52 selected theorems. [scripts/audit.py](../scripts/audit.py) rejects the run if any theorem is missing or uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
3. [Replay.lean](Replay.lean) replays every declaration in the Lean kernel, in two fresh processes. The first checks the large parity computation `Cutoff.ParityRun` against Std. The second imports that module and replays everything else. Local axioms are rejected.

[lean-log.txt](lean-log.txt) is the recorded output of a full run. Every CI run uploads a fresh log as the `lean-log` artifact. See the [Actions tab](https://github.com/arjanchaudharyy/accidental-mathematician/actions/workflows/verify.yml).
