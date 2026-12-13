# Moving delays in individual residue classes · 13 December 2026

[Proof draft](Partition-Sections.pdf) · [TeX](Partition-Sections.tex) · [Audit](Audit.lean) · [Replay output](../logs/sections-lean.txt) · [Stress checks](../logs/sections-stress.txt)

## Exact Lean statement

In [HalfPrefix](../lean/Prediction/HalfPrefix.lean), PartitionFilter.Pent.flipped_half_prefix proves the following for a list of s delays. At each index predict p(i) mod 2 by 1 XOR the s earlier parities. Count all mistakes with 0 ≤ i < N and i mod 2 = u. For each u in {0,1},

    N ≥ 640(s+1)²  implies  N < 160 (number of mistakes in that class)².

This is uniform in the delay magnitudes. Negative indices contribute zero. The formal statement even allows duplicate and zero entries in the list. Usual predictors use positive delays. Each sample uses a single fixed rule, possibly chosen in hindsight. The two separate lower bounds cannot be deduced by averaging the whole-prefix estimate.

### Proof map

- [DyadicTransfer](../lean/Prediction/DyadicTransfer.lean) proves section_identity and section_mask. On extracting indices 2^k i+u and rescaling to i, multiplication by E(q^(2^k)) becomes multiplication by E(q). The finite truncation b must reach the whole block. The code uses the actual ordinary partition enumeration and the earlier pentagonal theorem.
- dyadic_even and dyadic_odd transfer source weight to parity counts for every power of two. The source is the indicated section of B times E^(2^k−1), where B records the list. square_cover proves the integer identity for the prime-cover argument under a nonzero source coefficient and the stated arithmetic relations. In the earlier draft k=2t, so 2^k z² is square. This lemma alone supplies no primes.
- For k=1, source_pair bounds the source support by translates of pentagonal indices. Write L=g(m+1)=(3m²+5m+2)/2. For the first L terms of one section, the cumulative pentagonal sequence has at least (m+1)² ones. Each of s+1 delays accounts for at most 4m+3 positions and each flipped mistake for at most 2m+1. Thus if 8(s+1)≤m+1 there are at least (m+1)/4 mistakes. fit chooses 2L≤N<10(m+1)². Combining gives the stated constants.
- [HalfOdd](../lean/Prediction/HalfOdd.lean) proves many, survivors and half_odd. For N=g(2t+1), the reduction gives t ≤ s V + A W, where V bounds τ(24j) for 0<j<N and A counts odd outputs in the first N positions **of the selected section**. This last count covers original indices below 2N. PellBound N W is an explicit premise. The Section 6 proof in the PDF supplies it on paper. In this Lean definition a,b are natural numbers. The equations imply both are positive, since a² is positive and b=0 would force 24x+2=24d.
- The paper's sum of individual divisor costs is sharper than s V. The paper counts original indices below X directly. It treats D=4 by Jacobi and a second norm equation. These refinements have not been formalized.

## Replication

From the repository root use Lean 4.19.0 with Std and Python 3.

    ./scripts/sections.sh
    python3 scripts/sections_standalone.py > /tmp/Partition-Sections.lean
    lean /tmp/Partition-Sections.lean
    python3 problems/08-partition-parity-prediction/sections/stress.py | diff -u problems/08-partition-parity-prediction/logs/sections-stress.txt -

The audit checks 20 declarations and replays the safe project declarations of this dependency graph over Std. Axiom checks do not discharge theorem hypotheses. The separate stress script uses integer coin change and tests the identities, cancellations and norm conversions for all subsets of delays 1–12 at length 13, randomized lists with repetitions and past-prefix lags, and every single delay from 1 to 4096 at length 4096. It checks the explicit flipped inequality when applicable. Peak fibre sizes count representations x=d+Dg with x in the quadratic support, not predictor errors.

## Critical review and literature

- [Berndt, Yee and Zaharescu (2003), §3, (3.10)–(3.15)](https://www.mi.uni-koeln.de/NumberTheory/teaching/Seminare/Partitionen/pages/vortragS08.pdf) already use cancellation and difference-of-squares multiplicity for parity counts. The general method and unfiltered exponent should not be claimed as new. Their [2004 paper](https://doi.org/10.1515/crll.2004.008) explicitly treats finite perturbations. Full theorem-level comparison is still missing. In particular check constants for perturbations growing with the prefix and class restrictions.
- [Euler and Jacobi identities, Lemmas 2.1 and 2.2](https://www.d.umn.edu/~jsellers/Eckland_Sellers_DrakeCongruences_J_Analysis_Jan2025.pdf#page=5) fix the sign and exponent conventions. Jacobi's coefficient 2k+1 is odd for every k. D=4 requires 3a²−4b²=24d−1, so the norm of 2b+a√3 is 1−24d. The two signs are reversed in the norm. Neither equation has zero norm, even at d=0.
- [Wang, 2026 preprint](https://arxiv.org/pdf/2611.10899), introduction and Theorem 1.1, treats unfiltered counts, with stronger global exponents. [Bellaïche, Green and Soundararajan, Theorem 2](https://arxiv.org/pdf/1704.07440) uses a fixed prime multiplier. The two small moduli in this note bypass that result entirely.
- The root count in the paper uses coprimality with 6. Grouping by the gcd is necessary before inverting the second coordinate. Counting only primitive pairs without this step would miss solutions. Modulus one gives one class. Repeated norm values produce a logarithmic loss through units, so the argument does not recover the stronger odd error rate of the [dyadic draft](../predictors/README.md).
- To finish this route in Lean, prove the primitive root-class and unit-spacing bounds in PellBound, then Jacobi's mod-two identity and the analogous triangular transfer. For the original all-dyadic target, the outstanding work includes the discriminant coefficient identification, Hecke hypotheses for those coefficients, prime distribution, full large sieve and collision estimates, and the fixed-multiplier covering theorem with uniform thresholds. The original manuscript still needs those inputs in Lean. There is no conclusion here on density or universal congruence cutoffs.

The review and experiments are internal checks. No external peer review or priority determination has been obtained.
