# Reading the Lean proof

[Original question, after (40)](https://arxiv.org/pdf/2006.14069#page=31) · [Two-page mathematical draft](proof/Path-Ratio.pdf) · [Kernel transcript](../../verification/lean-log.txt)

## Statement audit

Let $N$ count vertices. In the code $n=N-1$, so labels run from $0$ through $n$. Shifting all labels by one preserves every edge length.

| Mathematical object | Lean encoding |
| --- | --- |
| Simple undirected graph | [Base](lean/PathRatio/Base.lean) uses a duplicate-free list of pairs with $0\le i<j\le n$. Isolated vertices are counted in the fixed ambient range. |
| Connectedness | A finite walk exists between every pair in the range. The edge constructor sorts its arguments. |
| Layout | A function on naturals whose values on the range permute that range. Values elsewhere never affect a valid edge. |
| Total cost | Sum of the two truncated differences on each pair. Exactly one difference can be positive. |
| Extrema $a,b$ | [Extrema](lean/PathRatio/Extrema.lean) requires a realizing layout and a universal bound for each value. Existence is a theorem. |
| Path | [Relabel](lean/PathRatio/Relabel.lean) requires a permutation carrying the edge list to precisely the consecutive pairs, in any edge order. |
| Tripod | [Tripod](lean/PathRatio/Tripod.lean) uses a simple spine with two nonempty sides and one additional vertex attached to its hub. The permutation fields cover all vertices and all edges exactly once. |
| Second place | [Classification](lean/PathRatio/Classification.lean) permits relabeling that tripod and requires at least one long-arm length to be even. The two variable lengths sum to $N-2$. For odd $N$ one is automatically even. For even $N$ both must be even. |

The comparison $bn\le (\lfloor N^2/2\rfloor-1)a$ uses natural products. The maximum ratio is an ordinary rational number. Only the floor in the numerator uses integer division. The analogous second-place comparison is $2bN\le (N(N+1)-6)a$. Its hypothesis excludes paths. The two attainment theorems supply witnesses, so the inequalities alone do not carry the burden of sharpness.

## Proof strategy

The written draft uses leaves and spanning trees. Lean proves the same statements by a different route. Here is the argument behind the code.

1. Fix any reference order and compare it with an arbitrary permutation $f$. [Relabel](lean/PathRatio/Relabel.lean) transports the result back to two arbitrary layouts.
2. In [Spine](lean/PathRatio/Spine.lean), shorten a walk from label $0$ to label $n$ by skipping to the last adjacent vertex whenever possible. The resulting simple path has no chords. It costs at least $n$ in the reference layout.
3. Give each vertex a doubled radius $r_i=|2f(i)-n|$. Twice the new length of an edge is at most the sum of its radii. The spine uses every interior radius twice and each endpoint once. Its endpoint radii sum to at least two. The sum over all vertices is $\lfloor N^2/2\rfloor$.
4. An edge off the spine with reference length $d\ge2$ has doubled new cost at most $nd$. A unit edge off the spine has at least one endpoint outside it. Pay $n$ plus the radius of that endpoint. Each outside vertex can occur at most once as a left and once as a right unit endpoint. [Budget](lean/PathRatio/Budget.lean) formalizes this accounting using lists without duplicates.
5. If the extra edges cost $t$ in the reference order, then the new doubled cost is at most $2(\lfloor N^2/2\rfloor-1)+nt$. The reference cost is at least $n+t$. Equality in the ratio forces no extra edges. [Sharp](lean/PathRatio/Sharp.lean) realizes the bound by recursively inserting two extreme labels.

## Second place

[Second](lean/PathRatio/Second.lean) and [Runner](lean/PathRatio/Runner.lean) prove the stronger inequality below for a reference edge list different from the natural chain. Write $d$ for its cost and $b$ for the new cost.

$$
2b+5\le N^2+(N-1)(d-N+1).
$$

If a unit edge is missing and the spine is monotone, some outside vertex has an unused incidence slot. Three distinct radii now contribute to the loss. If the spine is longer than its minimum, the extra length pays for that loss. If all unit edges occur, handle a chord of length two using its triangle and a longer chord using its cost alone.

At the runner-up ratio the minimum must be $N$. [Shapes](lean/PathRatio/Shapes.lean) and [Classification](lean/PathRatio/Classification.lean) show that exactly one edge is left over and it attaches one new vertex to an internal hub. With even $N$, equality forces alternating halves. Three odd arms would put all three leaves in the same half, which costs too much in radii. [Parity](lean/PathRatio/Parity.lean) proves that obstruction.

For the converse, [Tripod](lean/PathRatio/Tripod.lean) starts with the variable arm lengths $(1,2)$ and $(2,2)$ and their reversals. It grows an arm by two, shifting existing labels and adding extremes next to the hub. [Example](lean/PathRatio/Example.lean) attaches a leaf to vertex 2 of a path on $N-1$ vertices, witnessing second place for every $N\ge5$.

## Trust and limits

The six public theorem statements and their axiom dependencies are printed by [Audit.lean](../../verification/Audit.lean). The allowlist contains only propositional extensionality, classical choice and quotient soundness. [Replay.lean](../../verification/Replay.lean) reloads the project modules, rejects local logical axioms and uses Lean's own kernel to replay their safe, nonpartial declarations in a fresh environment over Std. This uses the same Lean kernel twice. No external proof assistant was used.

The proof is for finite connected simple undirected graphs with unweighted edges and unrestricted layouts. The code does not certify precedence, the bibliography, or the prose in the PDF. A human review of how these definitions correspond to the original paper is welcome.
