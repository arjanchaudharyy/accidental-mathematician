# Critical review · 13 December 2026

Model-assisted mathematical review, including separate adversarial checks. No independent human review or priority determination.

## A sharp obstruction on paper

Work over F₂, write P for the ordinary partition series, E for its Euler inverse, G for the generalized pentagonal numbers including zero. For a mask B of constant coefficient one put F = PB. Let w count nonzero coefficients through degree N−1. Then for N ≥ 2,

    |G ∩ [0,N)| ≤ w(B) + (w(F)−1) max_{1≤d<N} τ(24d).

Indeed EF=B. Each pentagonal g missing from B must cancel its constant-source contribution using a positive d in F with g−d pentagonal. For fixed d, the positive roots of 24g+1 and 24(g−d)+1 have squares differing by 24d. Their difference divides 24d and determines both roots. This proves the inequality including g=0, which is never missing.

For a period T target apply this to (1+q^T)B. The mask weight is at most 2(s+1) and the output weight at most T+2A. The standard divisor bound gives A ≫ε N^(1/2−ε) for fixed T and s=o(√N), for any fixed 0<ε<1/2. More precisely it suffices that 2(s+1) stay below the pentagonal count by a fixed positive proportion. This is the deterministic argument of [SparseMask](../../07-parkin-shanks-conjecture/notes/SparseMask.md) with an explicit mask cost. It is stronger on paper than the formal fourth-root estimate.

**Counterexample at the threshold.** Take B to be E truncated just below N. Its positive delays are exactly the positive pentagonal numbers below N, numbering √(8N/3)+O(1) by the two quadratic branches. Then PB=1 modulo q^N. The zero-target rule errs only at index zero. Thus the exponent 1/2 for the number of arbitrary delays is sharp for forcing divergence, even after any fixed positive warmup. This does not contradict a logarithmic mask budget or prescribe the optimal leading constant for affine rules. This argument still needs a formal pentagonal identity.

## Extension of the draft's weighted budget on paper

Write λ(h)=h/φ(h). For 1 ≤ u+qj ≤ X, 0 ≤ j < L, with q,L positive integers,

    Σ_j λ(u+qj) ≪ λ(gcd(u,q)) (L + log log(3X)).

Primes dividing q give exactly the common factor outside the parentheses. Split the remaining Euler factors at L into products s_j and t_j. Expanding the small factors over squarefree d gives weight 1/φ(d). Each d divides at most L/d+1 terms by coprimality. Therefore

    Σ s_j ≤ L ∏_p (1+1/(p(p−1))) + ∏_{p≤L}(1−1/p)⁻¹ ≪ L + log(2L).

Also max s_j ≪ log(2L) by Mertens. Each remaining prime greater than L occurs in at most one term. Up to Y=2L log(3X) their product of reciprocal Euler factors is O(log Y/log(2L)) by Mertens. Beyond Y there are at most L log X/log Y distinct primes since the product of all terms is at most X^L. Their log contribution is O(L log X/(Y log Y)), hence bounded. Now Σ(t_j−1) ≤ ∏ t_j−1, so Σ s_j(t_j−1) ≪ log Y. This proves the estimate.

Consequently any subset of a union of such windows qualifies for the draft's Theorem 1 if the sum of the displayed right sides fits its budget with a sufficiently small constant. In particular a consecutive window can start anywhere. For a periodic target with D dividing T, T=o(√X/log log X), difference by T, discard delays ≥ X and cancel duplicates. The original and translated consecutive windows cost O(L+log log(3X)) together, including λ(T) by the standard maximal order bound. For progression windows the same gcd factor survives when q divides T. The first T indices cost at most T, and every later nonzero difference charges one of two errors in the same class, at most twice per error. Thus, assuming the draft proof, consecutive windows of width c_D log X/(log log X)^(r−1) still work for such targets. These deductions have not been formalized.

## Prior work and unresolved overlap

- [Nicolas and Sárközy (1995)](https://doi.org/10.1215/ijm/1255986266), §2, study adjacent changes, the one-delay case.
- [Berndt, Yee and Zaharescu (2003)](https://www.mi.uni-koeln.de/NumberTheory/teaching/Seminare/Partitionen/pages/vortragS08.pdf), §3, especially (3.10)–(3.14), already use Euler cancellation and coverage. A mask 1+q^h describes excluding part h modulo two. Products of those factors exclude finite sets of parts.
- [The same authors (2004)](https://doi.org/10.1515/crll.2004.008), J. reine angew. Math. 566, 91–109, explicitly discuss differential equations and finite perturbations in the abstract. Full text comparison remains outstanding. In particular one must check dependence on the perturbation, whether arbitrary polynomial masks are admitted, and uniformity in the sample length.
- [Earlier source audit](../predictors/Review.md) covers later results on unfiltered counts, modular forms and related Lean developments. No exact prior match for the combined moving-mask and fixed-class result was identified in this search. Neither that negative search nor a Lean proof establishes novelty.

Run `python3 problems/08-partition-parity-prediction/uniform-bound/check_threshold.py` from the root. [Finite checks](../logs/uniform-bound-threshold.txt) use independent coin-change enumeration and exhaust the short masks. They are outside Lean.
