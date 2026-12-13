# Partition parity and sparse prediction
## Priority and publication review · 13 December 2026

**Decision.** Develop a short research manuscript around uniformity over moving sets of delays in individual classes. Keep the one-error threshold as a companion result. No exact predecessor was located in this search. No claim of priority is warranted yet. This is an internal review with four additional model searches, not human peer review. The source release is 455e9e1.

### What the comparison must preserve

For ordinary partitions with p(0)=1 and negative arguments zero, write B for the sum of q^h over H, a finite set including 0. Work modulo two and truncate below X. P is the ordinary partition series, E its Euler inverse. A_e counts coefficients of BP equal to e in a specified index class. Errors for a constant flip c are A_(1−c). One list is used throughout, including index zero. The list can change with X.

1. **Exact threshold, v0.14.** Minimize the number of positive delays subject to at most one error on the whole prefix. For X≥19, only the positive generalized pentagonal numbers below X, with no flip, minimize this cost up to reordering. At 18 a competing flipped rule has the same cost. Lean verifies the threshold. Linear complexity usually minimizes the largest lag and may skip initialization. Those conventions change the question.
2. **Main formal result, v0.15.** In each class modulo 2 separately, X≥640|H|² implies X<160 A₀². No constant depends on the locations of the delays. The exact arithmetic constants are useful for checking, but a stronger earlier theorem would supersede the result even with different constants.
3. **Small-modulus manuscript.** For D=2,4 the paper gives A₀ ≫ √X for |H|≤c√X, and A₁ ≫ √X/(log(2X)V) when the sum of τ(24h) over 0<h<X in H is at most c√X, V=max τ(j) for 1≤j≤24X. The improvement below removes log(2X). The odd estimate and D=4 are paper arguments. The earlier all-dyadic draft trades a smaller delay budget for a stronger odd estimate. Keep its proof status separate.

### Direct antecedents and their consequences

- [Merca, 2018, p. 60, equations (1)–(2)](https://aos.ro/wp-content/anale/MVol10Nr1Art.5.pdf). Euler gives EP=1. Merca records the partial-sum recurrence equivalent to E P/(1−q)=1/(1−q). Reassociating factors gives the perfect flipped mask E/(1−q). In the unflipped case the only possible error is forced at zero, so B=E. With the flip, B is E/(1−q), optionally plus q^d E for one error at positive d. These are identities modulo (2,q^X). Thus only a weight comparison and small boundary cases remain. This is the main reason to avoid selling 19 as a major standalone discovery.
- [Merca, 2017](https://doi.org/10.3906/mat-1604-124) computes parity via indices at most n/4. It optimizes a different resource from one fixed set of additive delays.
- [Choliy, Kolitsch and Sills, Partition Recurrences, Theorem 7, (8)](https://arxiv.org/pdf/1811.09206#page=7) gives precisely P E(q⁴) equal modulo two to the triangular-number series. Multiplication by B immediately gives the D=4 identity. For D=2, P E(q²)=E follows from Frobenius. Do not claim either identity.
- [Nicolas and Sárközy, 1995](https://doi.org/10.1215/ijm/1255986266) already consider adjacent changes, H={0,1} up to the starting convention. [Ahlgren, 1999](https://doi.org/10.1016/S0019-3577(99)80014-7) studies ordinary parity in fixed progressions. In the unfiltered case the even square-root scale and odd square-root divided by log scale have precedents. Each class modulo four has an odd value, witnessed at 0,1,6,3 respectively.
- [Berndt, Yee and Zaharescu, 2003, §3, (3.10)–(3.15)](https://www.mi.uni-koeln.de/NumberTheory/teaching/Seminare/Partitionen/pages/vortragS08.pdf) use coefficient cancellation and divisor bounds on the number of matches. This is real methodological overlap even where the quantifiers differ.
- **Largest unresolved comparison.** [Berndt, Yee and Zaharescu, J. reine angew. Math. 566 (2004), 91–109](https://doi.org/10.1515/crll.2004.008), [abstract](https://pure.psu.edu/en/publications/new-theorems-on-the-parity-of-partition-functions-2/). Finite perturbations and differential equations are explicit. The theorem statements could not be recovered from the publisher, historical author copies, CiteSeerX or downstream searches. Reference leads include zbMATH 1034.11059 and OpenAlex W1966093363. Check whether the paper admits arbitrary B, controls constants uniformly in degree and weight, and localizes to every index class. Excluding part h gives 1+q^h exactly. Products for finite exclusions are reciprocal, whereas 1+q+q³ is not. This test distinguishes finite deletions from general masks. It does not establish what the paper allows.
- [Wang, v2, November 2026, Theorem 1.1](https://arxiv.org/pdf/2611.10899) gives a much stronger global unfiltered exponent, 3/4 up to logs. That preprint is a reason to compare against the best available methods, not to market our work as an improvement for ordinary unshifted counts. The theorem does not state the uniform growing-mask estimate. A possible adaptation of its prime-pair method to the unfiltered classes needs separate checking.
- [Bellaïche, Green and Soundararajan, Theorem 2](https://arxiv.org/pdf/1704.07440) concerns primes represented by an element of a set plus a square, with a fixed multiplier. It is an input to the all-dyadic draft, not a direct statement of the prediction problem.

### A sharper manuscript argument, outside Lean

Retain **only unshifted** source points x with 3X/4 ≤ x < X in the desired class. There are ≫√X in either quadratic support, by periodicity in the quadratic parameter and the positive length of the resulting parameter interval. Each competing delay h removes at most τ(24h) by the difference of squares. Reduce the absolute budget constant as needed.

Each remaining x=d+Dg has an odd output at d and a pentagonal g. Put a²=Lx+1, b²=24g+1, L=24 for D=2 and L=8 for D=4. For fixed d use α=a+b√2 in the first case and α=2b+a√3 in the second. Their norms are 24d−1 and 1−24d respectively. In both cases

    √(18X) ≤ α ≤ 2√(24X+4).

Indeed the a term alone gives the lower estimate and Dg≤x gives the upper one. The ratio of any two such values is less than 3 for X≥1 when ordered larger over smaller. Group by the gcd j of the two coordinates, then by the root of K modulo |C|/j² as on page 3 of Partition-Sections, where K=2 or 3 and C is the norm. In one group the ratio is an integral unit of norm one. If greater than 1 its rational part is an integer at least 2, so the ratio is at least 2+√3. This contradicts the interval bound. Thus at most one point per group, at most τ(|24d−1|) per output, and

    A₁ ≫ √X / V.

No logarithmic factor is needed. The stronger local estimate is the same standard Pell argument restricted to comparable sizes. No independent priority claim is made for the technique.

**Rejected shortcut.** Counting all translates h as separate seed families does not automatically gain |H|. The norm then depends on d−h, so the capacity must also be summed over h.

**Possible dense-window corollary.** Fix η,δ>0. Suppose H⊆[0,L], |H|≥ηL and X^δ≤L≤c√X/log X. For each h count x=h+y in the same final quarter with y in the quadratic support. Intersections with other translates cost at most twice the sum of τ(24j) for 1≤j≤L, which is O(L log(2L)). This leaves ≫|H|√X distinct single-translate witnesses. The same norm argument applies since x−h≥X/2 for large X, and the ratio is still less than 3. Per d the total capacity is at most the sum of τ(|24(d−h)−1|) over h. For d≤2L this is O(L log X) by ordinary summation and bounded multiplicity. For d>2L enlarge to the enclosing integer interval and apply [Shiu (1980)](https://doi.org/10.1515/crll.1980.313.161) to τ with modulus one and interval length at least a fixed positive power of its endpoint. This suggests A₁ ≫_{η,δ} √X/log X, while A₀ already satisfies the stronger square-root estimate. This is an exploratory deduction pending direct verification of the short-interval input and a dedicated prior-art search.

### Publication assessment

A fixed-mask asymptotic with constants depending on H is insufficient for growing masks. Conversely an existing bound with explicit dependence on the number of terms, uniformly in their sizes, might already imply the draft without using predictor terminology. The decisive comparison is the latter, not a keyword match.

The search covered publisher records, author PDFs, arXiv, indexed sequence and recurrence references, and backward citations. Search families included sparse and linear recurrences, minimum weight, binary prediction, Euler partial sums, partition parity changes, finite perturbations and exclusions, shifted sums, arithmetic progressions, and Pell overlaps. Coverage of subscription databases, unindexed texts and unpublished manuscripts was incomplete. No independent human review was requested.

Recommended lead result: bounds uniform over arbitrary moving delays in each of two and four classes, with the explicit Lean estimate and the sharp one-error result as supporting material. Before submission obtain and read the 2004 paper, verify the dense-window deduction against later work, and obtain a human number theorist's assessment. This review changes no Lean declarations.
