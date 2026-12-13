# Uniform errors for partition parity · v0.13

**v0.14** · [Verified pentagonal expansion, sharp threshold and stronger global inequalities](../threshold/README.md). Earlier status statements below describe the previous release.

[Three-page note](Partition-Rate.pdf) · [Proof map and source review](Review.md) · [Recorded build](../logs/uniform-bound-lean.txt)

Write A for the number of wrong guesses on indices 0 through N−1. A guess is a constant bit XOR the parities at s positive delays. Values before zero are zero. One list applies throughout the sample. Even a list chosen after seeing all N answers is covered.

**Unconditional Lean theorem.** For an absolute K, whenever 4t² < N,

    t ≤ K ((1 + 2A)(s + 1))².

Thus 1 + A is at least a constant times N^(1/4)/(s+1) for large N. This interpretation takes t as the integer part of √(N−1)/2. The formal statement uses integers. It permits growing lags, duplicates and even lags beyond the sample. The zero lag is forbidden because copying the answer wins every time.

## Reproduce from the repository root

Use Lean 4.19.0 with Std.

    ./scripts/rate.sh
    python3 scripts/rate_standalone.py > /tmp/Partition-Rate.lean
    lean /tmp/Partition-Rate.lean

The first command also checks the auxiliary sieve and Hecke modules. It checks 34 selected axiom reports against propext, Classical.choice and Quot.sound and replays the imported project declarations over Std. The standalone file includes only the proof chain for the prediction bounds. No coefficient table, prime distribution estimate or modular form hypothesis enters those bounds. For large finite examples use [the separate packed verification procedure](../predictors/README.md).

## Formal proof map

- [UniformPrediction](../lean/Prediction/UniformPrediction.lean) gives affine_lower, odd_lower, periodic_lower, arbitrary_errors, memory_bound and trimmed. The periodic target costs T boundary terms plus twice the error count. Fixed initial omissions are allowed in trimmed.
- [PredictionGap](../lean/Prediction/PredictionGap.lean) proves LogD.mistake. With maximum lag M and period T ≥ 1, some mistake occurs strictly after L and by (2(L+M+2T)+1)². In particular, perfect affine prediction for M ≤ i < N forces N ≤ (4M+5)².
- [LogDerivative](../lean/Prediction/LogDerivative.lean) and [ParityRate](../lean/Prediction/ParityRate.lean) implement the cleared logarithmic derivative and the support argument in the note. [Audit](Audit.lean) prints the precise statements including the hypotheses of the auxiliary results.

## What is missing from the stronger dyadic proof

The [earlier draft](../predictors/Partition-Predictors.pdf) targets at least a constant times √X/log log X errors in **each** fixed dyadic class for eligible growing masks. The proof above aggregates all classes. It cannot be restricted to an arbitrary class just by averaging.

1. [Convolution](../lean/Prediction/Convolution.lean) proves finite product identities and source extraction. Still needed are Euler's pentagonal support, the identification with the required power of Δ modulo two and the translations of the indices.
2. [HeckeSupport](../lean/Prediction/HeckeSupport.lean) proves implications. Instantiate Killed at depth r+1, the nonzero coefficient at 1 after r applications of T₅, and Quadratic for primes congruent to 5 modulo 8 on the actual series. This requires the specific Nicolas–Serre inputs. None follows just from the type of a coefficient function.
3. [SieveBound](../lean/Prediction/SieveBound.lean) proves a cleared finite lower bound. For all primes through 2^B, ρ in {1,2} with ρ(p)<p and Q ≥ 2^(16B), the restricted sum is at least B²/8 times the product of 1−1/p over primes with ρ=1. Take B=floor(log₂ Q/16) for large Q. Identify this sum inside the real sieve denominator and prove the large sieve estimate itself.
4. Supply quantitative primes in fixed progressions, the collision sums uniformly over moving shifts, the Bellaïche–Green–Soundararajan prime-cover argument with fixed multiplier, complement counts and all asymptotic thresholds. See [the earlier audit](../predictors/Review.md).

There is no inference here about half density or a universal congruence cutoff.
