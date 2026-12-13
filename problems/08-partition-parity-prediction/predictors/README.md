# Predicting partition parity in dyadic progressions

**v0.17** · [Density-one rigidity for whole prefixes](../rigidity/README.md). The per-progression question remains distinct.

**v0.15** · [Explicit modulo-two flipped bound, section identities and proof draft for two small moduli](../sections/README.md). The full dyadic claim below remains a paper argument.

**v0.14** · [Verified pentagonal expansion, sharp threshold and stronger global inequalities](../threshold/README.md). Earlier status statements below describe the previous release.

**v0.13** · [Verified whole-prefix bound and remaining dyadic obligations](../uniform-bound/README.md)

**v0.13** · [Verified whole-prefix bound and remaining dyadic obligations](../uniform-bound/README.md)

[Working paper](Partition-Predictors.pdf) · [Source](Partition-Predictors.tex) · [Literature and review](Review.md) · [Kernel log](../logs/predictors-lean.txt)

The proposed theorem concerns a fixed binary affine rule. It guesses the parity of p(n) by taking the XOR of some earlier partition parities and optionally flipping the result. The set of lags can change with the sample size X. Within that sample it stays fixed. The lower bound holds separately in each residue class modulo any fixed power of two. For modulus 16 the allowed window has size c log X, where c is some sufficiently small positive constant. The statement does not apply to arbitrary nonlinear rules, time-varying rules or unrestricted windows.

## What is verified

| Claim | Evidence |
|---|---|
| A finite Euler inverse certificate represents the actual parity of ordinary partition numbers | [BitFilter.lean](../lean/Prediction/BitFilter.lean), proof for every width |
| A list of nonnegative lags computes exactly the corresponding sum modulo two, with negative indices set to zero | Same file, theorem filtered |
| The first 65,536 bits pass the inverse test, so those results apply simultaneously to every lag list on the prefix | [Generated Lean proof](../lean/Prediction/FilterExample.lean) |
| A T-periodic target forces at most T boundary losses plus twice the number of errors after differencing on a class with D dividing T | [PeriodicLoss.lean](../lean/Prediction/PeriodicLoss.lean), theorem filter_loss |
| For each class modulo 16, the minimum error count over all 131,072 affine rules with 16 lags lies between 1,898 and 1,917 out of 4,095 | [Exact Python experiment](experiment.txt), outside Lean |
| Theorems on asymptotic error counts and the sieve estimate | Paper argument only |

## Reproduction

Run in the repository root with Lean 4.19.0, Python 3.10+ and Bash on Linux. The large proof uses a larger thread stack. The replay uses a 256 MiB process stack limit.

```sh
./scripts/prediction.sh
python3 problems/08-partition-parity-prediction/predictors/experiment.py | diff -u problems/08-partition-parity-prediction/predictors/experiment.txt -
python3 scripts/predictor_standalone.py > /tmp/Partition-Filter.lean
ulimit -s 262144
lean -s 131072 /tmp/Partition-Filter.lean
```

To check a different prefix length, run the following in the repository after building Prediction.BitFilter.

```sh
python3 problems/08-partition-parity-prediction/predictors/generate.py 4096 > /tmp/Sample.lean
lake env lean -s 131072 /tmp/Sample.lean
```

The untrusted generator uses Jacobi's triangular recurrence. The Lean kernel checks each proposed word by multiplying by the finite Euler product. Reading coefficient zero at the most significant position makes each factor a right shift and XOR. The word never grows past its original width. Each of L steps processes up to L bits, so this is still quadratic in bit operations. We have not replayed the older billion-term table in Lean.

The experiment groups the 65,520 full windows by the target index modulo 16. Bin each 16-bit history by its signed target count. A Walsh–Hadamard transform yields agreements minus errors for every XOR mask. Selecting the sign handles both constants. The script recomputes each winning rule directly. Bit zero of a mask denotes p(n−1). These are in-sample minima. They do not predict out-of-sample performance or establish an asymptotic density.
