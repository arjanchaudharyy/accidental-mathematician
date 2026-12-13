# Contributing

A better argument, a counterexample, or a reference to an earlier solution is welcome. Open an issue with the source, the exact statement and a small example. Give an earlier author full credit, even if the result was rediscovered independently.

## Adding a problem

1. Create `problems/NN-short-name/`. Use the next free number.
2. Write `README.md`. Start with the summary table used by the other problems: source, status, Lean, computation, logs. State the strongest claim the evidence supports. Keep wider conjectures separate.
3. Put the written proof or counterexample in `proof/` or `paper/`.
4. For a Lean proof, put the modules in `lean/<Library>/` and add a `[[lean_lib]]` entry with that `srcDir` to `lakefile.toml`. Import the library in `Research.lean`. Add its public theorems to `verification/Audit.lean`, `scripts/audit.py` and `verification/Replay.lean`. Keep the standard-library-only dependency policy, or update the replay base explicitly.
5. Put computational checks in `checks/`. Make `scripts/finite.sh` write their output to `logs/`. CI fails if the committed logs do not reproduce.
6. Run `./scripts/formal.sh` and `./scripts/finite.sh`, plus any separate script your problem needs (see the table in the root README). State model use and human contributions. Add a row to the table in the root README.
   Problem 08's [rigidity digests](problems/08-partition-parity-prediction/rigidity/SHA256SUMS) cover `lakefile.toml`, the rigidity scripts and the Lean modules they import. If you change one of those files, regenerate the digests and `standalone.sha256` in the same commit. `./scripts/density-reproduce.sh` fails in CI otherwise.
7. Request review of the mathematical statement as well as the proof. Do not claim priority from an absence of search results.

The scheduled partition search uploads artifacts only. A person reviews results before they are merged. Provide attribution and publication permission for any third-party contribution.
