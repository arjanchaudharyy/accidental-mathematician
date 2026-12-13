# Two errors and an explicit starting point

Supplement to v0.17 · proof on paper plus finite enumeration · 13 December 2026

**Claim.** At every prefix length N ≥ 51, allowing at most two mistakes leaves Euler's rule uniquely shortest except precisely when N is one or two greater than a generalized pentagonal number. The last section sharpens the threshold to 32. The general density theorem has an unconditional Lean proof. This supplement has not been formalized.

Use the conventions of Partition-Density.pdf. Put S(t) = {generalized pentagonal numbers in [0,t)}, including zero. Let s(t) be its cardinality, and put c = √(8/3). For integer t ≥ 1,

    c√t − 2 ≤ s(t) ≤ c√t + 2.

Indeed take m ≥ 1 with g_m ≤ t < g_(m+1). Then 2m−1 ≤ s(t) ≤ 2m+1. For the lower estimate, if t = g_m then c√t ≤ 2m. Otherwise s(t) ≥ 2m and c√t < 2m+2. For the upper estimate, c√t ≥ 2m−1 by squaring.

## Reduction

At N ≥ 51 we have m ≥ 6. For a flipped competitor, the estimate on the first g_m terms gives m² ≤ 2m+1+2(2m−1) = 6m−1, impossible. For an unflipped competitor, index zero is necessarily an error. With no other error the reduced mask equals E. With a second error d, 0 < d < N, the reduced mask equals E + q^d E modulo q^N. Any repeated or invisible delays only increase cost. Conversely every such reduced mask is realizable, since the constant term is one.

Let L=N−d, t=s(L) and r count x in S(L) with d+x in S(N). The cost change is exactly t−2r. For L=1 or 2, nonpositive change occurs precisely if [d,N) contains a pentagonal number. Taking d=N−1 or d=N−2 shows that these short tails produce exactly the claimed exception set. For larger L we now exclude nonpositive change once N ≥ 100000.

## Small shift, d < N/2

Each match yields positive odd roots u²=24(d+x)+1 and v²=24x+1. The strictly ordered factor pair ((u−v)/2,(u+v)/2) of 6d determines x, so 2r ≤ τ(6d).

For every integer n ≥ 1 we have τ(n) ≤ 4 n^(1/3). To check it, maximize (e+1)³/p^e over exponents e ≥ 0. Its ratio at the next exponent is ((e+2)/(e+1))³/p, decreasing with e. For p=2,3,5,7 the maxima are 8, 3, 8/5, 8/7 respectively, and for larger primes the maximum is one. Their product is less than 64.

Consequently 2r ≤ 4(3N)^(1/3) < √N < c√(N/2)−2 ≤ t. The first strict inequality follows from N > 4^6 · 9 = 36864, and the second from N ≥ 100000.

## Large shift, d ≥ N/2

Here L ≤ d and hence (√N−√d)/√L ≤ √2−1 < 5/12. Therefore

    r ≤ s(N)−s(d) ≤ c(√N−√d)+4 ≤ (5/12)(t+2)+4.

For t ≥ 59 this is strictly below t/2. For 3 ≤ t ≤ 58 we use the spacing in [d,N). As d ≥ 50000 > g_182 = 49595, consecutive pentagonal numbers in this interval are separated by at least 182. In fact the two successive gaps at pair index i are i and 2i+1. From t ≥ c√L−2 we have L ≤ 3(t+2)²/8. Consequently

    r ≤ 1+(L−1)/182 < 1+3(t+2)²/1456 < t/2.

For the last inequality the difference between the middle expression and t/2 is convex in t and negative at both endpoints 3 and 58. This finishes the infinite tail.

## Reproducible finite part

Run python3 Two-Error-Sweep.py with Python 3. For each d the score t−2r changes only when the new index is d+x with x pentagonal. The sweep updates the score there, and adds the whole subsequent interval to a difference array whenever the score is nonpositive. This checks all shifts without a quadratic loop over lengths. The output was

    tested N=51.. 100000 score updates 34425996 exceptional lengths 1012
    disagreements with first-two rule []

The script checks the existence of a rival, which suffices for failure of unique optimality. It does not assert that all rivals in the finite range are short tails. The sweep uses the pentagonal formula and is independent of the earlier dynamic-programming parity computation. The numerical part is not a Lean certificate.

## Sharpening the initial threshold to 32

For 19 ≤ N ≤ 50 use the independent all-residual enumeration in problems/08-partition-parity-prediction/rigidity/independent.py from the v0.17 repository. This includes flipped rules. Intersecting its reported failures with [32,50] gives exactly 36, 37, 41, 42, as predicted by the pentagonal indices 35 and 40. At N=31 the cost is eight and two minimizers exist at budget two. The last pentagonal index there is 26. Since the difference is five, the proposed pattern fails at 31. Together with the argument above this makes **32 the least threshold** for the first-two rule, conditional only on correctness of the finite computations. The word threshold here refers to classification at two errors, distinct from the one-error threshold 19.
