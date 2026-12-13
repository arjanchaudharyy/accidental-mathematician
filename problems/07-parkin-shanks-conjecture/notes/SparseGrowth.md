# Balanced partition filters can violate every fixed quadratic growth bound

**Scope.** This paper argument concerns random sums of shifted partition parities. It does not decide the growth inequality for ordinary partitions. It identifies a limitation of extending that inequality to nearby generating functions. The proof has not been formalized in Lean or independently reviewed.

## Statement

Use the probability space and notation of [SparseMask.md](SparseMask.md). Fix $0<\varepsilon<1/2$, set $X_0=1$ and independently choose $X_h=1$ with probability $\tfrac12(h+1)^{-1/2+\varepsilon}$ for each $h\ge1$. Define

$$
b_i=\sum_{h=0}^i X_h p(i-h)\pmod2,\qquad
Y_i=(-1)^{b_i},\qquad S(t)=\sum_{0\le i<t}Y_i,\qquad F(N)=\sum_{t=1}^N S(t)^2.
$$

**Claim.** With probability one, simultaneously for every real $c\ge0$,

$$
\limsup_{\substack{N\to\infty\\N=2^j}}
\frac{F(2N)-cF(N)}{N^2}=+\infty .
$$

The same samples almost surely have the normality and discrepancy estimates in [SparseMask.md](SparseMask.md). We also prove a sharper upper bound for their energy below. Thus even $F(N)=O(N^2\log\log N)$ and normality together allow infinitely many violations of $F(2N)\le4F(N)+CN^2$ for every fixed $C$. Over the binary field the Euler product times the series of $b_i$ equals $\sum X_h q^h$, which almost surely has only $O_\varepsilon(N^{1/2+\varepsilon})$ nonzero coefficients below $N$. The claim continues to hold conditionally after setting any fixed number of initial mask bits to zero beyond $X_0$, so any desired finite prefix of the original partition sequence can be preserved.

## 1. Conditional product bounds

Condition on any prescribed values of $X_1,\ldots,X_R$ for a fixed $R\ge0$. Write $\mathbb E_R,\Pr_R$ for this conditional law. For each fixed integer $u\ge1$ and any nonempty finite set $I$ of at most $u$ distinct indices with $m=\max I$ sufficiently large,

$$
\left|\mathbb E_R\prod_{i\in I}Y_i\right|\le \exp(-c_0m^{\varepsilon/2}).
\tag{1}
$$

Indeed, apply Sections 1 and 2 of [SparseMask.md](SparseMask.md) with the one-element pattern $\{0\}$ and the polynomial $\sum_{i\in I}q^{m-i}$. The product depends on at least a constant times $m^{1/2-\varepsilon/2}$ independent mask bits before conditioning. At most $R$ are removed. Each remaining bit contributes a factor at most $\exp(-(m+1)^{-1/2+\varepsilon})$ to the absolute expectation. Only the threshold for $m$ needs to depend on $R$ and $u$. Summing (1) for pairs yields

$$
\mathbb E_R S(t)^2=t+O_{R,\varepsilon}(1)
$$

uniformly in $t$, since $\sum_{m\ge1}m\exp(-c_0m^{\varepsilon/2})<\infty$.

## 2. An averaged increment and its moments

Put

$$
A_N=N^{-3/2}\sum_{i=N}^{2N-1}(2N-i)Y_i,\qquad
Z_N=S(N)/\sqrt N,\qquad V_N=F(N)/N^2.
$$

The preceding second moment gives $\mathbb E_R Z_N^2\to1$ and $\mathbb E_R V_N\to1/2$. For each fixed integer $k\ge0$ and each $U\in\{1,Z_N^2,V_N\}$, we claim

$$
\mathbb E_R[A_N^{2k}U]=M_k\mathbb E_R U+o(1),\qquad M_k=\frac{(2k)!}{2^k k! 3^k}.
\tag{2}
$$

In the expansion of $A_N^{2k}$, a term with any index of odd multiplicity leaves an uncancelled index at least $N$ even after multiplication by any monomial of $U$, whose indices are all below $N$. Formula (1) applies after removing pairs since the total degree is at most $2k+2$. The absolute sum of the coefficients before taking expectations is at most $N^k\max(1,N)$, using $\sum_i (2N-i)N^{-3/2}\le\sqrt N$ over the indicated block and the analogous bound $N$ for $U$. Exponential decay makes this contribution $o(1)$.

Terms with all multiplicities even contribute exactly their coefficients times $\mathbb E_R U$. For $k>0$, those with fewer than $k$ different indices have total weight $O_k(N^{-1})$ since each weight in $A_N$ is at most $N^{-1/2}$. Pairing the $2k$ slots in $(2k)!/(2^k k!)$ ways gives the contribution from $k$ distinct indices. For each pairing, allowing repeated indices adds only $O_k(N^{-1})$ weight by the same estimate. Its unrestricted weight is

$$
\left(N^{-3}\sum_{l=1}^N l^2\right)^k\to 3^{-k}.
$$

This gives (2), including the trivial case $k=0$. In particular the limiting moments are independent of the prescribed prefix.

## 3. A positive chance of arbitrarily large excess

Fix integers $c\ge1$, $C\ge1$ and write $W_N=(F(2N)-cF(N))/N^2$. Cauchy–Schwarz applied to the $N$ prefixes $S(N+1),\ldots,S(2N)$ gives

$$
W_N\ge (Z_N+A_N)^2-(c-1)V_N
\ge A_N^2/2-Z_N^2-(c-1)V_N .
$$

The first inequality uses $\sum_{t=N+1}^{2N}S(t)=N^{3/2}(Z_N+A_N)$. Define $D_N=A_N^2/2-Z_N^2-(c-1)V_N-C$. By (2),

$$
\mathbb E_R[A_N^{2k}D_N]\longrightarrow
M_k\left(\frac{2k+1}{6}-1-\frac{c-1}{2}-C\right)=:\eta.
$$

Choose $k$ large enough to make $\eta>0$. Whenever $D_N>0$ we have $W_N>C$, and always $D_N\le A_N^2/2$. Thus

$$
\mathbb E_R[A_N^{2k}D_N]\le
\tfrac12\sqrt{\mathbb E_R[A_N^{4k+4}]\Pr_R(W_N>C)}.
$$

It follows that $\liminf_N\Pr_R(W_N>C)\ge4\eta^2/M_{2k+2}>0$. This lower bound does not depend on $R$ or on the values of the conditioned bits.

## 4. From positive probability to probability one

Let $B$ be the event that $W_{2^j}>C$ infinitely often. Every tail union of these events has conditional probability at least $\delta=4\eta^2/M_{2k+2}$ by the preceding bound, so $\Pr_R(B)\ge\delta$ by continuity from above. No independence between scales is needed.

Consequently $\Pr(B\cap H)\ge\delta\Pr(H)$ for every finite union $H$ of prefix cylinders. These sets form an algebra generating the product sigma algebra. The inequality is preserved under increasing unions and decreasing intersections by continuity of probability, so the monotone class theorem extends it to all measurable $H$ in that sigma algebra. Taking $H=B^c$ gives $\Pr(B^c)=0$.

Intersect over positive integers $c,C$. Since $V_N\ge0$, replacing $c$ by a smaller nonnegative real can only increase $W_N$. This proves the claim for all real $c\ge0$.

## 5. A simultaneous almost-sure upper bound

At $N=2^j$ take $k=\lceil\log j\rceil$, with $j$ sufficiently large. The argument in Section 3 of [SparseMask.md](SparseMask.md) at ambient scale $N$ gives, uniformly for $1\le t\le N$,

$$
\mathbb E |S(t)|^{2k}\le (8kN)^k+o(1).
$$

Indeed, in the tuple expansion an odd-multiplicity index at least $N^{1/4}$ gives total contribution at most $N^{2k}\exp(-c_2 N^{\varepsilon/8})$ in absolute value by Section 2 of that note (the bound there allows up to $2k$ indices at this scale). With all unpaired indices below $N^{1/4}$, the counting bound in that note applies unchanged since the range of every index is merely shortened from $N$ to $t$.

By convexity $F(N)^k\le N^{k-1}\sum_{t=1}^N |S(t)|^{2k}$, so $\Pr(F(N)>128 k N^2)\le 2\cdot16^{-k}$ for all large $j$. The sum over $j$ converges. Thus almost surely $F(N)=O(N^2\log\log N)$ at dyadic $N$ and hence at all large $N$ by monotonicity. This is consistent with the unbounded limsup at the smaller scale $N^2$.

## Why this leaves the original question open

The exceptional mask $X_h=0$ for every $h>0$ has probability zero. Conditioning on finite prefixes does not allow passage to this single infinite mask. Estimate (1) uses randomness essentially. The result rules out a general quadratic bound based only on sparsity of the Euler product times the series and balance of the parity sequence. It does not rule out an argument exploiting the exact reciprocal identity for ordinary partitions.
