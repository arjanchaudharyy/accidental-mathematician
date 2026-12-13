# Contributing

A better argument, a counterexample, or a reference to an earlier solution is welcome.
Open an issue with the source, exact statement, and a small example. Give an earlier
author full credit even if the result was rediscovered independently.

## Adding a result

1. Start in `experiments/<slug>/`. Record inputs, stopping rule, bounds, and code.
2. Write a proof or exact counterexample in `results/<slug>/`. Explain the strongest claim the evidence supports. Keep wider conjectures separate.
3. For a Lean proof, import the module in `Research.lean`. Add its public theorems to `Audit.lean`, `scripts/audit.py` and `Replay.lean`. Include a guide to the mathematical definitions. Keep the current standard-library dependency policy or explicitly update the replay base.
4. Run the relevant checks. State model use and human contributions, and update the status table.
5. Request review of the mathematical statement as well as the proof. Do not claim priority from the absence of search results.

The scheduled experiment saves artifacts. A person reviews the results before merging changes. Provide attribution and publication permission for any third-party contributions.
