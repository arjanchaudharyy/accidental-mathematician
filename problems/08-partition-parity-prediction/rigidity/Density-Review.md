# An originality and proof audit for density-one rigidity

13 December 2026 · v0.17 · Accidental Mathematician

## Decision

The density-one theorem is ready for specialist review. The available sources do not establish priority. No exact match was located for the simultaneous quantifiers below. The argument is elementary enough that an unpublished observation or an earlier general lemma could materially affect publishability. The exact description of exceptions is a separate mathematical argument awaiting formalization.

## Target for comparison

For every fixed rational exponent a/b below 1/4 and fixed positive integer C, for every positive integer L, all sufficiently large X admit a list covering the exceptional lengths with length at most X/L. For every positive N through X outside that list, the only affine rule at or below Euler's delay count with A^b ≤ C N^a is Euler's, up to permutation. The input is never edited, all predictions count from index zero and delays are charged by number of entries. The exceptional list must work for all rules simultaneously. A theorem for each fixed lag list with an exceptional set depending on that list would not suffice.

The paper refinement concerns the exact exceptional windows. For a fixed integer B it predicts an asymptotic count H_B sqrt(8X/3) + O_B(1). Here H_B is a first-crossing statistic of ordinary partition parity with one optional shift. An earlier paper on one-shift correlations could therefore be relevant even if it does not use the word prediction.

## Primary sources and the closest argument

- [NIST DLMF §27.14](https://dlmf.nist.gov/27.14) and [Merca, 2018, equations (1)–(2)](https://aos.ro/wp-content/anale/MVol10Nr1Art.5.pdf). Euler inversion and partial sums already determine the exact masks for the unflipped one-error rule and flipped zero-error rule. No historical claim applies to those identities.
- [Berndt, Yee and Zaharescu, 2003, §3](https://www.mi.uni-koeln.de/NumberTheory/teaching/Seminare/Partitionen/pages/vortragS08.pdf). The counting of coincidences via factorization of quadratic differences has direct precedent. Check equations (3.10)–(3.15). The new comparison being assessed counts contributions from two columns of unequal visible lengths.
- [Berndt, Yee and Zaharescu, 2004, journal record](https://www.degruyterbrill.com/document/doi/10.1515/crll.2004.008/html) and [institutional abstract](https://pure.psu.edu/en/publications/new-theorems-on-the-parity-of-partition-functions-2/). Finite perturbations are explicit. Full text was not recovered, so do not attribute a particular restriction to that paper. Check for arbitrary binary polynomial multipliers, uniformity of all constants as degree and support grow, and sharp equality or exceptional-set statements. Removing finitely many allowed part sizes gives a product of reciprocal binary factors. Such deletions alone cannot represent every binary mask, for instance 1+q+q³. This example is a test, not an inference about the paper.
- [Inan, Kairouz and Özgür, Sparse Combinatorial Group Testing, IEEE Transactions on Information Theory 66 (2020), Lemma 1 and preceding proof](https://par.nsf.gov/servlets/purl/10217656). This is a direct combinatorial precedent newly identified for this review. Their proof bounds coverage of a column by d others by d times the maximum pairwise overlap. Applying that count separately to two selected columns gives the private points used here. The global minimum column weight in the truncated Euler matrix is one, so the lemma's global disjunctness guarantee alone is ineffective. The local counting step is standard.
- [Meidl and Winterhof, Definition 10.4.10](https://research.sabanciuniv.edu/id/eprint/21908/1/HFFchapter10-4.pdf). The definition of k-error linear complexity edits sequence symbols and minimizes the recurrence order. A bound in that metric requires a reduction before it can imply a claim here.
- [Gomez, Ono, Saad and Singh, v2](https://arxiv.org/abs/2411.16968v2) give additional pentagonal recurrences. Compare the precise allowed inputs and initialization before treating an identity as a competitor.
- [Liuquan Wang, Theorem 1.1](https://arxiv.org/pdf/2611.10899). The stronger global count for each parity of the ordinary sequence does not give the minimum over shifted sums, or the required simultaneous exceptional set. No improvement to ordinary unfiltered counts is claimed. No external Lean project is used.

The previous Rigidity-Literature.md gives the earlier chronology and additional references. This update checked variants of “partition parity linear complexity”, “pentagonal sparse recurrence errors”, “shifts partition numbers parity”, “unique neighbor expansion column intersections”, “maximum overlap disjunct matrix”, and exact title and author searches on finite perturbations. The search is reproducible as a list of leads, not as a guarantee of identical ranked results. Subscription literature, non-English sources, theses and recent unindexed work remain incomplete.

## Adversarial checks

1. **Quantifier order.** The Lean list of exceptions precedes N, the bit and the delay list. Prefixes through X are inclusive. The estimate counts length with repetitions, which can only weaken the upper bound.
2. **Circularity.** The direct definition uses the true p(i−h), with negative arguments contributing zero. The bridge to the convolution count is proved in specification. The ordinary enumeration theorem establishes membership and absence of duplicates. Exponentiation in the formal statements uses natural numbers.
3. **Small prefixes and invisible lags.** The classification theorem for density one allows an initial segment. Duplicate and unused delays consume cost. The permutation conclusion precludes ties from padding. A fixed budget of two does allow a tie at N=128. The independent enumeration is a finite check, not a proof of any large threshold.
4. **Private-point count.** Both selected columns are truncated. A surviving point cannot be in both, and a positive error with too long a visible translate is impossible. The exponent 1/4 follows from the available number of pentagonal positions in a gap of order square root N. Its optimality is unknown.
5. **Window argument.** For B ≤ N^α choose r with 2α+2/r < 1/2. The localization width is then little-oh of the previous pentagonal gap. In the final interval a competing mask can remove only the last Euler term and add at most one. If the replacement precedes the removed term, the altered residual has an even longer prefix to check. Monotonicity of W follows by keeping the same h, allowing h beyond the shorter prefix. This reduction, the first-crossing interpretation and the counting asymptotic remain paper-only.
6. **Formal coverage.** The audit and standalone build cover the imported modules leading to Prediction.Density. The repository's unrelated conjectures and every residue-class problem are outside this certificate.

## Outstanding work

Obtain a full-text review of the 2004 paper and follow its citations. Seek an independent specialist's critique of the endpoint classification and the novelty of the application of disjunctness. Formalize the mask subtraction and the exact window statement. Establish any improvement at the critical exponent separately. No person was contacted. This is model-generated analysis, not human peer review.
