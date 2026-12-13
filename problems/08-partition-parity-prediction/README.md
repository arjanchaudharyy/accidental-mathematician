# 08 · How well can a linear rule predict partition parity?

| | |
| --- | --- |
| **Source** | A question from this project's work on [Parkin–Shanks](../07-parkin-shanks-conjecture/README.md). It asks how many mistakes a fixed binary affine rule must make. The rule guesses the parity of $p(n)$ as a constant bit XOR the parities at earlier positions. |
| **Status** | **Two results.** The uniform whole-prefix bound is proved in Lean, unconditionally. The stronger bound in each dyadic class is a **proposed theorem**, with open formal obligations. Both await independent review. |
| **Lean** | Library `Prediction`, unconditional. It imports the partition counter from [problem 04](../04-partition-universal-cutoff/lean/Cutoff) and the Euler-product recurrence from [problem 07](../07-parkin-shanks-conjecture/lean/ParkinShanks). |
| **Computation** | An exact search over all 131,072 affine rules with 16 lags in each class modulo 16. Finite checks of the threshold example. |
| **Logs** | [Uniform bound Lean log](logs/uniform-bound-lean.txt) · [Predictors Lean log](logs/predictors-lean.txt) · [Experiment](predictors/experiment.txt) · [Threshold checks](logs/threshold.txt). CI regenerates all of them. |
| **Files** | [lean/](lean) · [uniform-bound/](uniform-bound/README.md) three-page note, audit and replay · [predictors/](predictors/README.md) working paper, generator, experiment, audit and replay |

## Results in this folder

| Result | Status | Where |
| --- | --- | --- |
| With $s$ positive delays and $A$ mistakes on $N$ terms, $(1+A)(s+1)$ grows at least like a constant times $N^{1/4}$. The lags may vary with $N$. | **Lean, unconditional.** It counts the entire prefix. | [uniform-bound/](uniform-bound/README.md) · [Partition-Rate.pdf](uniform-bound/Partition-Rate.pdf) |
| The exponent $1/2$ for the number of arbitrary delays is sharp for forcing divergence | Paper argument with finite checks. The pentagonal identity it needs is not formalized. | [uniform-bound/Review.md](uniform-bound/Review.md) |
| A lower bound on the errors in **each** fixed power-of-two class, for windows of size $c\log X$ | **Proposed theorem.** Lean checks the finite framework and a 65,536-term certificate. The asymptotic argument is on paper. | [predictors/](predictors/README.md) · [Partition-Predictors.pdf](predictors/Partition-Predictors.pdf) |

## Verify

Run from the repository root with Lean 4.19.0.

```sh
./scripts/rate.sh         # uniform bound: build, audit 34 theorems, replay over Std
./scripts/prediction.sh   # predictors: regenerate the certificate, audit, replay over Std
```

The `Prediction` library is not part of the main `lake build`. It builds only through these two scripts, or with `lake build Prediction`. CI runs both scripts on every push.
