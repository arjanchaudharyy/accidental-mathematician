# A sparse random sum of shifts of partition parity

**Scope.** This is a paper proof of a metric result. It does not establish Parkin–Shanks for the unmodified partition function. No novelty claim is made. The estimates below concern a single random set of shifts, chosen once and reused at every index.

## Statement

Let $p(n)$ be the ordinary partition function with $p(0)=1$ and $p(n)=0$ for negative $n$. Fix $0<\varepsilon<1/2$. Take $X_0=1$, and for $h\ge1$ take mutually independent bits with

$$
\Pr(X_h=1)=\frac12(h+1)^{-1/2+\varepsilon}.
$$

Define $b_n=\sum_{h=0}^n X_h p(n-h)\pmod2$, choosing $b_n\in\{0,1\}$. With probability one, the following hold simultaneously.

1. The number of selected shifts up to $N$ is $O_\varepsilon(N^{1/2+\varepsilon})$ for all sufficiently large $N$.
2. For every fixed length $L\ge1$ and word $w\in\{0,1\}^L$,

$$
\#\{0\le n<N:(b_n,\ldots,b_{n+L-1})=w\}
=2^{-L}N+O_{L,\varepsilon}(\sqrt{N\log N})
$$

for all sufficiently large $N$. In particular the resulting sequence is normal in base two. The threshold may depend on the random sequence.

## 1. A deterministic distance estimate

In $\mathbb F_2[[q]]$ write $P=\sum_{n\ge0}p(n)q^n$ and $E=\prod_{j\ge1}(1-q^j)$. Euler's product and pentagonal identities give $PE=1$ and $E=\sum_{g\in G}q^g$, where $G=\{k(3k-1)/2:k\in\mathbb Z\}$. See [NIST DLMF §27.14](https://dlmf.nist.gov/27.14). The exponents are distinct because $24g+1=(6k-1)^2$ and the opposite signs cannot both equal $-1$ modulo 6.

Let $B$ be any binary polynomial with $B(0)=1$ and at most $u$ nonzero terms. Write $D=BP$. For every positive $g\in G$ up to $M$ with $[q^g]B=0$, the term $[q^0]D\,[q^g]E=1$ in $[q^g]DE$ must be cancelled. Hence $g=d+g'$ with $d>0$, $[q^d]D=1$ and $g'\in G$. Each $d$ accounts for at most $\tau(24d)$ distinct $g$, since

$$
24d=(\sqrt{24g+1}-\sqrt{24g'+1})(\sqrt{24g+1}+\sqrt{24g'+1}),
$$

and the first positive factor determines the second and then $g$. Here $\tau$ counts positive divisors. There are at least $c\sqrt M$ positive $g\le M$ for large $M$, by taking positive $k\le\sqrt{M/2}$. Consequently

$$
\#\{1\le d\le M:[q^d]D=1\}\ \ge\
\frac{c\sqrt M-u}{\max_{1\le d\le M}\tau(24d)}.
$$

For every $\delta>0$, $\tau(t)\le C_\delta t^\delta$. Indeed for primes $\ell\ge2^{1/\delta}$ and $a\ge0$ we have $a+1\le2^a\le\ell^{a\delta}$. The finitely many smaller primes contribute at most the product of their finite suprema $\sup_{a\ge0}(a+1)\ell^{-a\delta}$.

## 2. Uniform cancellation of products of signs

Fix a nonempty set $F\subseteq\{0,\ldots,L-1\}$ and let $Y_n=(-1)^{\sum_{f\in F}b_{n+f}}$. For any nonempty set $I$ of distinct nonnegative indices put $m=\max I$, $f_*=\max F$, $M=m+f_*$. The exponent of $\prod_{n\in I}Y_n$ is linear in the random bits. The coefficient of $X_h$ is $[q^{M-h}]BP$, with

$$
B=\left(\sum_{n\in I}q^{m-n}\right)\left(\sum_{f\in F}q^{f_*-f}\right).
$$

Both factors have constant term one. Overlap between the shifted words therefore causes no problem. The polynomial has at most $|I|L$ nonzero terms.

Suppose $|I|L\le c\sqrt M/2$. Applying Section 1 with $\delta=\varepsilon/2$ and discarding the possible term $d=M$ corresponding to the deterministic bit $X_0$, we obtain at least $c_1 M^{1/2-\varepsilon/2}$ contributing independent bits for sufficiently large $M$. Each contributes a factor $1-(h+1)^{-1/2+\varepsilon}$ to the absolute expectation, at most $\exp(-(M+1)^{-1/2+\varepsilon})$. This gives

$$
\left|\mathbb E\prod_{n\in I}Y_n\right|
\le \exp(-c_2 M^{\varepsilon/2})
$$

with $c_2>0$ depending only on $\varepsilon$. In particular the second moment of $\sum_{n<N}Y_n$ is $N+O_{L,\varepsilon}(1)$ by summing the two-index bound over $m$.

## 3. High moments and normality

Take $k=\lceil\log N\rceil$ with natural logarithm, and expand the $2k$-th moment of $S_N=\sum_{0\le n<N}Y_n$. Each tuple reduces to the product on the indices $I$ occurring an odd number of times.

If some index in $I$ is at least $N^{1/4}$, then $|I|L\le2kL\le c\sqrt M/2$ for sufficiently large $N$. The absolute contribution of all these tuples together is at most $N^{2k}\exp(-c_2N^{\varepsilon/8})=o(1)$.

For all remaining tuples, designate one occurrence of each odd-multiplicity index. There are at most $2^{2k}$ choices of designated positions. If $j$ positions are designated, each has at most $\lceil N^{1/4}\rceil\le\sqrt N$ possible values for large $N$. The remaining positions pair into equal indices. They have at most $(2k)^k$ pairings and $N^{k-j/2}$ assignments per pairing. This includes $I=\varnothing$. Thus

$$
\mathbb E S_N^{2k}\le (8kN)^k+o(1).
$$

Markov's inequality now gives $\Pr(|S_N|>\sqrt{128kN})\le2\cdot16^{-k}$ for large $N$. This is summable. By the union bound on tails, almost surely only finitely many exceptions occur. The countably many nonempty finite sets $F$ may all be treated on one probability-one event. Expanding the word indicator

$$
2^{-L}\prod_{i=0}^{L-1}(1+(-1)^{w_i+b_{n+i}})
$$

proves the claim.

Finally the expected number of selected shifts up to $N$ is $O_\varepsilon(N^{1/2+\varepsilon})$ by integration, and its variance is at most the mean by independence. Chebyshev's inequality bounds the probability of exceeding twice the mean by the reciprocal mean. This is summable at $N=2^j$ since the mean is also bounded below by a constant times $N^{1/2+\varepsilon}$, using the last half of the terms. Monotonicity gives the bound between powers of two.

## The obstruction

The unfiltered mask $X_h=0$ for every $h>0$ has probability zero since the sum of the selection probabilities diverges. The cancellation in Section 2 comes from integrating over the mask. It need not persist for that exceptional mask. The deterministic distance estimate alone does not bound the unfiltered imbalance.
