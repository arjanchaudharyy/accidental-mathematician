# 08 · How well can a linear rule predict partition parity?

| | |
| --- | --- |
| **Source** | A question from this project's work on [Parkin–Shanks](../07-parkin-shanks-conjecture/README.md). It asks how many mistakes a fixed binary affine rule must make. The rule guesses the parity of $p(n)$ as a constant bit XOR the parities at earlier positions. |
| **Status** | **Proved in Lean, unconditionally:** the uniform whole-prefix bound, the exact one-error optimum for every prefix of at least 19 terms, an explicit bound in each class modulo 2 for flipped rules, and density-one rigidity of Euler's rule in the rational-power form. The stronger bound in each dyadic class is a **proposed theorem**, with open formal obligations. All results await independent review. |
| **Lean** | Library `Prediction`, unconditional. It imports the partition counter from [problem 04](../04-partition-universal-cutoff/lean/Cutoff) and the Euler-product recurrence from [problem 07](../07-parkin-shanks-conjecture/lean/ParkinShanks). |
| **Computation** | An exact search over all 131,072 affine rules with 16 lags in each class modulo 16. A direct enumeration of all 16,515,072 reduced rules at lengths 18–23. Stress tests of the section identities. A two-error sweep to $N = 100{,}000$. All use ordinary partition counts, not the pentagonal identity. |
| **Logs** | Lean: [uniform bound](logs/uniform-bound-lean.txt) · [predictors](logs/predictors-lean.txt) · [threshold](logs/threshold-lean.txt) · [sections](logs/sections-lean.txt) · [rigidity](logs/density-lean.txt). Computation: [experiment](predictors/experiment.txt) · [uniform-bound checks](logs/uniform-bound-threshold.txt) · [optimum check](logs/optimal-check.txt) · [direct enumeration](logs/direct-check.txt) · [section stress](logs/sections-stress.txt) · [finite rigidity](rigidity/finite.txt) · [two-error sweep](rigidity/two-error-sweep.txt). CI regenerates all of them. |
| **Files** | [lean/](lean) · [uniform-bound/](uniform-bound/README.md) · [threshold/](threshold/README.md) · [sections/](sections/README.md) · [rigidity/](rigidity/README.md) · [predictors/](predictors/README.md). Each has its paper, audit and replay. |

## Results in this folder

| Result | Status | Where |
| --- | --- | --- |
| With $s$ positive delays and $A$ mistakes on $N$ terms, $(1+A)(s+1)$ grows at least like a constant times $N^{1/4}$. The lags may vary with $N$. | **Lean, unconditional.** It counts the entire prefix. | [uniform-bound/](uniform-bound/README.md) · [Partition-Rate.pdf](uniform-bound/Partition-Rate.pdf) |
| The exponent $1/2$ for the number of arbitrary delays is sharp for forcing divergence | Paper argument with finite checks. The pentagonal identity it needs is not formalized. | [uniform-bound/Review.md](uniform-bound/Review.md) |
| For every $N \ge 19$, the rule that XORs the parities at all positive pentagonal numbers below $N$ is the unique shortest rule with one mistake, up to order. At $N = 18$ a flipped six-delay rule ties it. Lean also proves $(\max(2m-s,0))^r \le C_r N A^r$ for every positive integer $r$. | **Lean, unconditional** (`optimum`, `edge18`, `sharp_power`). The $N^{1/2-\varepsilon}$ form is a paper consequence. | [threshold/](threshold/README.md) · [Partition-Threshold.pdf](threshold/Partition-Threshold.pdf) |
| A flipped rule with $s$ delays and $N \ge 640(s+1)^2$ makes more than $\sqrt{N/160}$ mistakes in **each** class modulo 2 | **Lean, unconditional** (`flipped_half_prefix`). Unflipped rules and classes modulo 4 are a proof draft. The Lean step `half_odd` takes a Pell-type bound as an explicit hypothesis. | [sections/](sections/README.md) · [Partition-Sections.pdf](sections/Partition-Sections.pdf) |
| Euler's delays stay the unique shortest rule, up to order, with up to $O(N^{\alpha})$ mistakes, $0 \le \alpha < 1/4$, on a density-one set of prefix lengths | **Lean, unconditional,** for the form $A^b \le C N^a$ with $b > 4a$, and a quantitative finite bound (`density_one`, `quantitative`). The step to real exponents and the exact exceptional-window count are paper arguments. | [rigidity/](rigidity/README.md) · [Partition-Density.pdf](rigidity/Partition-Density.pdf) · [Partition-Rigidity.pdf](rigidity/Partition-Rigidity.pdf) |
| A lower bound on the errors in **each** fixed power-of-two class, for windows of size $c\log X$ | **Proposed theorem.** Lean checks the finite framework and a 65,536-term certificate. The asymptotic argument is on paper. | [predictors/](predictors/README.md) · [Partition-Predictors.pdf](predictors/Partition-Predictors.pdf) |

## Verify

Run from the repository root with Lean 4.19.0.

```sh
./scripts/rate.sh               # uniform bound: build, audit 34 theorems, replay over Std
./scripts/threshold.sh          # one-error optimum: audit 22 theorems, replay over Std
./scripts/sections.sh           # classes modulo 2: audit 20 theorems, replay over Std
./scripts/rigidity.sh           # density-one rigidity: audit 31 theorems, replay over Std
./scripts/density-reproduce.sh  # rigidity.sh plus file digests, standalone export and finite replication
./scripts/prediction.sh         # predictors: regenerate the certificate, audit, replay over Std
```

The `Prediction` library is not part of the main `lake build`. It builds only through these scripts, or with `lake build Prediction`. CI runs all of them on every push. The Python checks run in `./scripts/finite.sh`.
