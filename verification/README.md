# Verification

These files check the main Lean proofs in the repository at once. `scripts/formal.sh` runs them in this order.

1. `lake build` builds the libraries `PathRatio`, `FiveTerm`, `Cutoff` and `ParkinShanks`. Each library lives in its problem folder.
2. [Audit.lean](Audit.lean) prints the axioms of 87 selected theorems. [scripts/audit.py](../scripts/audit.py) rejects the run if any theorem is missing or uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
3. [Replay.lean](Replay.lean) replays every project declaration in the Lean kernel, in two fresh processes. The first checks the large parity computation `Cutoff.ParityRun` against Std. The second imports that module and replays everything else. Local axioms are rejected.

[lean-log.txt](lean-log.txt) is the recorded output of a full run. Every CI run uploads a fresh log as the `lean-log` artifact. See the [Actions tab](https://github.com/arjanchaudharyy/accidental-mathematician/actions/workflows/verify.yml).

## Separate modules

Some modules are checked by their own scripts, so that the main replay stays small. Each script builds the module, audits its axioms and replays it in the kernel.

| Script | Module | Audit and replay files | Recorded log |
| --- | --- | --- | --- |
| `scripts/five.sh` | `Cutoff.Five` | [AuditFive.lean](../problems/04-partition-universal-cutoff/AuditFive.lean), [ReplayFive.lean](../problems/04-partition-universal-cutoff/ReplayFive.lean) | [five-lean.txt](../problems/04-partition-universal-cutoff/logs/five-lean.txt) |
| `scripts/witness.sh` | `ParkinShanks.Witness` | [Audit.lean](../problems/07-parkin-shanks-conjecture/witness/Audit.lean), [Replay.lean](../problems/07-parkin-shanks-conjecture/witness/Replay.lean) | [first-failures-lean.txt](../problems/07-parkin-shanks-conjecture/logs/first-failures-lean.txt) |
| `scripts/rate.sh` | `Prediction` (uniform bound) | [Audit.lean](../problems/08-partition-parity-prediction/uniform-bound/Audit.lean), [Replay.lean](../problems/08-partition-parity-prediction/uniform-bound/Replay.lean) | [uniform-bound-lean.txt](../problems/08-partition-parity-prediction/logs/uniform-bound-lean.txt) |
| `scripts/prediction.sh` | `Prediction` (certificate) | [Audit.lean](../problems/08-partition-parity-prediction/predictors/Audit.lean), [Replay.lean](../problems/08-partition-parity-prediction/predictors/Replay.lean) | [predictors-lean.txt](../problems/08-partition-parity-prediction/logs/predictors-lean.txt) |

`scripts/small-lean.sh` checks the Std-only files of problems 05 and 06. `scripts/exports.sh` compiles each single-file export with plain Lean.
