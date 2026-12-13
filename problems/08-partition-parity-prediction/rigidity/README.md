# Density-one rigidity of Euler prediction · v0.17

[Manuscript](Partition-Density.pdf) · [Historical and mathematical review](Density-Review.md) · [Clean log](../logs/density-lean.txt)

Run from a fresh checkout with Lean 4.19.0, Lake, Python 3, Bash and GNU coreutils. Std ships with Lean. No mathlib or downloaded data are needed.

~~~sh
./scripts/density-reproduce.sh
# Add --paper to compile the manuscript twice with pdfLaTeX.
~~~

The optional paper path uses mathpazo, microtype, geometry, AMS packages, hyperref, xcolor and Poppler for text comparison when PDF bytes differ. The script checks file digests, builds Prediction.Density, audits axiom lists, replays imported safe project declarations over Std, compiles the flattened proof and compares the independent finite experiment with finite.txt. It does not certify the paper text. For a lighter check use ./scripts/rigidity.sh. To extract the standalone source run python3 scripts/rigidity_standalone.py > /tmp/Partition-Density.lean and then lean /tmp/Partition-Density.lean.

## Review order

1. [Rigidity.lean](../lean/Prediction/Rigidity.lean) defines prediction and mistakes using ordinary partitions. specification proves equality to the internal residual count. unique_shortest concludes an equivalence with permutation of Euler's delays. one_step handles both bits.
2. [Stability.lean](../lean/Prediction/Stability.lean) proves localization, stability, rigid and eventual. The parameters now allow a truncated final gap. These signatures generalize the v0.16 interface.
3. [Density.lean](../lean/Prediction/Density.lean) proves density_one and quantitative. A tolerance of 1/L holds for all sufficiently large X with a single exceptional list for all competitors. The natural-power statement is the formal headline. Translation to real exponents uses elementary inequalities outside Lean.
4. Section 4 of the paper and its counting consequence remain separate. The exact test is not in the imported proof. The predecessor PDF and review are retained as historical documents. The corresponding old proof is commit a5fe22a of the upstream bundle. That commit is not part of this repository's history. The [v0.16 Lean log](../logs/rigidity-v0.16-lean.txt) is kept for reference.

The proof does not settle Parkin–Shanks or the full dyadic prediction problem.

## Digests in this repository

[SHA256SUMS](SHA256SUMS) and [standalone.sha256](standalone.sha256) were regenerated for this repository's folder layout. The upstream files hash the same sources under their old `Research/` paths, with `Research.` module names. Apart from those names, the regenerated standalone export is identical to the upstream export. The upstream export digest e2adf300…abeea54 was checked before the move.
