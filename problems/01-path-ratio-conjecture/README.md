# 01 · The path ratio conjecture

| | |
| --- | --- |
| **Source** | Ferrer-i-Cancho, Gómez-Rodríguez and Esteban, [arXiv:2006.14069](https://arxiv.org/pdf/2006.14069#page=31), after equation (40), page 31 |
| **Status** | **Proved.** The result also holds for all connected graphs, not only trees. Second place is classified exactly. |
| **Lean** | Unconditional. Only the standard axioms `propext`, `Classical.choice` and `Quot.sound` are used. |
| **Computation** | Exhaustive search over all connected graphs on 2–8 vertices |
| **Logs** | [Lean log](../../verification/lean-log.txt) · [Finite checks](logs/finite-checks.txt) |

## The question

Give each vertex a different label from 1 to $N$. An edge costs the absolute difference of its labels. Let $D$ be the total cost. Compare the largest possible total $D_{\max}$ with the smallest $D_{\min}$. Which connected simple graph has the largest ratio $D_{\max}/D_{\min}$?

![Maximum-cost labelings for eight vertices. The path scores 31/7. The tripod with arms 1, 2, and 4 scores 33/8.](figures/eight.svg)

## Result

**The path is the unique maximizer.** The conjecture was stated for trees. The Lean development covers every connected simple graph on $N\ge2$ vertices.

$$
\frac{D_{\max}}{D_{\min}}\le\frac{\lfloor N^2/2\rfloor-1}{N-1}.
$$

**Second place.** For $N\ge5$, among all graphs other than the path, the largest ratio is

$$
\frac{N+1}{2}-\frac{3}{N}.
$$

Every graph that attains this value is a tripod with arms of lengths $1,a,b$, where $a,b\ge1$ and $a+b=N-2$. For even $N$, both $a$ and $b$ must be even. Each such tripod attains the bound.

| Claim | Lean declaration |
| --- | --- |
| Both optima exist | [extrema_exist](lean/PathRatio/Extrema.lean) |
| Upper bound and unique maximizer | [extremal_ratio](lean/PathRatio/Extrema.lean) |
| A path realizes both costs | [extremal_attained](lean/PathRatio/Extrema.lean) |
| Runner-up bound for all non-paths | [runner_bound](lean/PathRatio/Runner.lean) |
| All runner-up shapes, in both directions | [runner_iff](lean/PathRatio/Classification.lean) |
| A runner-up exists at every eligible size | [runner_attained](lean/PathRatio/Example.lean) |

Lean uses $n=N-1$ and labels $0,\ldots,n$. To compare the formal statements with the question, read the [definition guide](DEFINITIONS.md).

## Files

| Folder | Contents |
| --- | --- |
| [proof/](proof) | [Two-page note](proof/Path-Ratio.pdf), its [Typst source](proof/path.typ) and [notes](proof/NOTES.txt). The note uses a different proof route from the Lean development. |
| [figures/](figures) | Page images of the note and the eight-vertex figure |
| [lean/](lean) | Lean 4 formalization (library `PathRatio`) |
| [checks/](checks) | [Subset DP over the graph atlas](checks/verify.py), [labeled-graph DP in C++](checks/all.cpp), [direct permutation enumeration](checks/Check-Layouts.py) |
| [logs/](logs) | Output of the checks. CI regenerates it on every push and fails on any difference. |

## Verify

Run these from the repository root.

```sh
./scripts/formal.sh     # Lean build, axiom audit, kernel replay
./scripts/finite.sh     # all computational checks; rewrites logs/
```

The direct check scores every labeling of each connected graph on 2–8 vertices, up to isomorphism. At eight vertices alone, this is 11,117 graphs times 40,320 permutations, or 448,237,440 evaluations. A separate subset algorithm checks 1,893,730 connected labeled graphs on 3–7 vertices.

## Independent check

Denys Piven formalized the argument for trees separately, in Lean 4 with Mathlib. That repository also proves the second-place bound for trees and checks every tree up to 16 vertices: [DenysPiven/Path-Ratio-Conjecture](https://github.com/DenysPiven/Path-Ratio-Conjecture).

## Priority

No earlier proof is known to us. Historical priority has not been established. Please [open an issue](../../CONTRIBUTING.md) if you know of earlier work.
