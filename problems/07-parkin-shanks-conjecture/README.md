# 07 · Parkin–Shanks conjecture: are even and odd partition values equally common?

| | |
| --- | --- |
| **Source** | Parkin and Shanks (1967) conjectured that $p(n)$ is even for half of all $n$ in the limit. See [Formal Conjectures](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Paper/PartitionParity/). |
| **Status** | **Open.** This folder holds partial results and counterexamples to proposed proof strategies. It does not prove or disprove the conjecture. |
| **Lean** | Library `ParkinShanks`, unconditional. It proves an exact equivalent criterion, a scale reformulation, a cubic upper bound and the first all-index failures of a proposed energy bound. The criterion itself remains unproved. |
| **Computation** | Exact partition parities through $2^{31}$ terms, with two independent coefficient identities and an inverse check |
| **Logs** | [Energy experiment](logs/energy.txt) · [Two Euler steps](logs/two-steps.txt) · [Contraction table](contraction/energy27.txt) · [Billion-term table](extended/energy30.txt) · [2^31 scan](witness/scan.txt) and [checks](witness/checks.txt) · [First-failures Lean log](logs/first-failures-lean.txt) · [Main Lean log](../../verification/lean-log.txt). CI regenerates all of them. |
| **Files** | [lean/](lean) · [paper/](paper) two short notes · [notes/](notes) paper arguments · [checks/](checks) · [contraction/](contraction) · [extended/](extended) · [witness/](witness) |

## Results in this folder

| Result | Status | Where |
| --- | --- | --- |
| The conjecture is equivalent to the energy $F(N)/N^3\to0$ along powers of two | Lean, unconditional. The energy estimate is open. | [Criterion](#what-lean-proves) · [ParkinShanks.lean](lean/ParkinShanks/ParkinShanks.lean) |
| A scale-to-scale reformulation via the Euler product over $\mathbb F_2$ | Lean, unconditional. The estimate is open. Four failures of normalized monotonicity are found numerically. | [Scale analysis](paper/Scale-Audit.pdf) · [Scale.lean](lean/ParkinShanks/Scale.lean) · [contraction/](contraction/README.md) |
| The proposed uniform quadratic bound fails for $C=4$ and $C=5$ at $2^{29}$ | Exact computation through $2^{30}$, outside Lean. Lean proves a cubic upper bound and an equivalent omitted-part formulation. | [Growth bounds](paper/Growth-Bounds.pdf) · [extended/](extended/README.md) |
| The first all-index failures of that bound are at 149 ($C=4$) and 161 ($C=5$) | Lean, unconditional, including minimality. The scan to $2^{31}$ is an exact computation. | [First failures](witness/First-Failures.pdf) · [witness/](witness/README.md) |

Run `./scripts/witness.sh` for the first-failures module and `./scripts/large.sh` for the three large computations.

[Lean criterion](lean/ParkinShanks/ParkinShanks.lean) · [Window identity](notes/Energy.md) · [Exact experiment](logs/energy.txt) · [Fixed filters](notes/Filters.md) · [Dyadic lower bounds](../05-partition-parity-dyadic/README.md)

Write D(n) for the absolute difference between the even and odd counts among p(0) through p(n−1). The conjecture says D(n)/n tends to zero. The Lean definition uses every reciprocal positive integer as an error tolerance. The number p counts descending lists of positive parts with sum n, as verified by Ordinary.enumeration.

## What Lean proves

Let F(N) be the sum of D(n)² over 1 ≤ n ≤ N. The theorem ParkinShanks.criterion proves the conjecture equivalent to F(N)/N³ tending to zero just along powers of two. Each step changes D by at most one. The finite inequality D(n)³ ≤ 3 F(n) therefore excludes hidden spikes between these endpoints whenever the energy estimate holds. The converse follows from summing the squared discrepancy bounds after a fixed initial segment.

The missing step is proving that decay for ordinary partitions. This equivalence holds for every binary sequence with the same definitions. A solution needs information specific to partitions. The weaker lower bounds on each parity do not supply that information.

The overlapping-window statistic in Energy.md is different from the prefix sum F. The two criteria share the same limiting goal. Only the prefix criterion is in Lean. For an isolated check, run from the repository root.

```sh
python3 scripts/parkin_standalone.py > ParkinShanks.lean
lean ParkinShanks.lean
python3 problems/07-parkin-shanks-conjecture/checks/energy.py | diff - problems/07-parkin-shanks-conjecture/logs/energy.txt
```

## Evidence and prior work

The first 1,048,576 terms include 524,695 even counts and 523,881 odd counts. A finite prefix cannot settle an asymptotic statement. See [Formal Conjectures](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Paper/PartitionParity/) for the research problem and [Wang](https://arxiv.org/abs/2611.10899) for a global lower bound. The proposed refinements and independent notes in this repository await review.

## A second attempt at the limit

[Two-page scale analysis](paper/Scale-Audit.pdf) · [Lean recurrence](lean/ParkinShanks/Frobenius.lean) · [Lean estimate](lean/ParkinShanks/Scale.lean) · [Numerical audit](contraction/README.md)

For each power of two N we can reconstruct the first 2N parities from the first N using the Euler product over the two-element field. Lean proves this directly from the partition counter. It also proves that balance is equivalent to the positive part of F(2N) − 4F(N) being little-o of N³ at these scales. A quadratic upper bound on this excess would suffice. The reported C++ run checked every coefficient up to index 134,217,727 and the quadratic inequality only at the dyadic endpoints in that range. The limiting estimate remains open.

The [periodic example](contraction/periodic.py) shows why low input energy cannot suffice for arbitrary input blocks. The [prime-pair obstruction](notes/PrimePairBarrier.md) shows how two fixed families of exact prime-pair equations can coexist with any limiting density. The [random mask draft](notes/SparseMask.md) proves a related almost-sure result by adding independent sparse randomness to the problem. Neither sequence is the original partition sequence. These mathematical notes have not been peer reviewed or formalized in Lean.

## The uniform bound with C = 4 fails

[Two-page note](paper/Growth-Bounds.pdf) · [Reproduction instructions](extended/README.md) · [Exact table](extended/energy30.txt) · [Rational audit](extended/audit.txt)

The doubling from 2²⁹ to 2³⁰ gives (F(2N) − 4F(N))/N² = 52070392943888251/9007199254740992. Thus even C = 5 fails at this scale. No conclusion follows about an eventual bound, a larger constant or the conjecture. These numerical data are outside Lean.

[Envelope](lean/ParkinShanks/Envelope.lean) proves F(2N) − 4F(N) ≤ Q(N+D(N)) − 4Q(D(N)), with Q the sum of the first squares. Even at zero endpoint bias the right side has cubic order. [Omit](lean/ParkinShanks/Omit.lean) proves the exact equivalent growth test in terms of partition coefficients with one part size omitted. A lower bound on their weighted count is missing.

### Limits of other proof strategies

These are paper arguments for different sequences. None settles the original limit.

- [Two Euler steps](notes/TwoSteps.md) and [finite checker](checks/two_steps.py) exhibit a balanced input whose first iterate stays balanced but whose second iterate has odd density 3/8.
- [Independent signs](notes/RandomModel.md) and [random sparse filters](notes/SparseGrowth.md) examine how balance can coexist with failures for every fixed C.
- [Deterministic sparse filters](notes/DeterministicMask.md) propose a construction of a normal sequence from shifted partition bits. The construction changes the sequence.
