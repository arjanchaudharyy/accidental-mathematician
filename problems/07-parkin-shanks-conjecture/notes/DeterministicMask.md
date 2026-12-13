# A computable sparse sum of shifts with normal binary output

**Scope.** This research note derandomizes a variant of [the sparse random mask argument](SparseMask.md). It concerns a different sequence from ordinary partition parity. The argument has not been independently reviewed or verified in Lean. Priority is unknown.

## Proposed theorem

Let $p(m)$ be the number of ordinary integer partitions of $m$, including $p(0)=1$. There is one deterministic set $H$ of nonnegative shifts containing zero such that

$$
 |H\cap [0,N]|\le \sqrt N\,2^{O(\log N/\log\log N)}
$$

for all large $N$. The indicator of $H$ through $N$ can be computed in time polynomial in $N$. For the bits

$$
 b_t=\sum_{h\in H,\ h\le t}p(t-h)\pmod 2,
$$

every fixed binary word $w$ of length $L\ge1$ satisfies

$$
 \#\{0\le t<N:(b_t,\ldots,b_{t+L-1})=w\}
 =N/2^L+O_L\!\left(\sqrt N(1+\log N)^{5/2}\right).
$$

In particular the output is normal in base two. The mask is computed once in increasing order, with earlier choices never revised. The polynomial time bound is asymptotic and has a large exponent.

## 1. The reference measure and a finite choice rule

We use probabilities only to specify numbers in the algorithm. For $h\ge1$ set

$$
 j(h)=\lfloor\log_2 h\rfloor,\qquad
 l_j=\lfloor\log_2(j+2)\rfloor,\qquad
 u_j=\lceil16j/l_j\rceil .
$$

For $j=j(h)$ let

$$
 \rho_h=2^{-1-\max(0,\lfloor j/2\rfloor-u_j)},\qquad
 w_h=2^{-\lceil j/2\rceil-2u_j}.
$$

In the reference measure take $X_0=1$ and independent bits $X_h$ with probability $\rho_h$ of one. Set $H=\{h:X_h=1\}$ and define $b_t$ from these bits as above.

For nonempty $F\subseteq\{0,\ldots,L-1\}$ write $Y_F(t)=(-1)^{\sum_{f\in F}b_{t+f}}$. For $N=2^i$, let $\mathcal D_i$ consist of all intervals of integers $[k2^v,(k+1)2^v)$ contained in $[0,N)$ with $0\le v\le i$, and set

$$
 U_{i,F}=\sum_{J\in\mathcal D_i}\left(\sum_{t\in J}Y_F(t)\right)^2.
$$

Use the nonnegative potential

$$
 V=\sum_{h\ge1}w_hX_h+
 \sum_{i\ge1}\frac{1}{2^i(i+1)^4}
 \sum_{L=1}^{i+1}4^{-L}
 \sum_{\varnothing\ne F\subseteq\{0,\ldots,L-1\}} U_{i,F}.
$$

At step $n\ge1$, retain the terms $h\le n$ and $i\le I_n=16\lceil\log_2(n+2)\rceil$ to define the finite potential $V_n$. Choose $X_n$ to minimize the conditional expectation of $V_n$ given the prefix already chosen and the candidate value of $X_n$. Break ties in favor of zero. Future bits in this calculation use their reference probabilities.

## 2. A distance estimate for the partition sequence

Over $\mathbb F_2$ let $P(q)=\sum p(m)q^m$ and $E(q)=1/P(q)$. By [Euler's product and pentagonal number identities](https://dlmf.nist.gov/27.14), $E=\sum_{g\in G}q^g$ with $G=\{k(3k-1)/2:k\in\mathbb Z\}$. If $B$ is a binary polynomial of constant term one and at most $v$ nonzero terms, put $D=BP$. Then for large $M$,

$$
 \#\{1\le d\le M:[q^d]D=1\}
 \ge \frac{c\sqrt M-v}{\max_{1\le d\le M}\tau(24d)}
$$

for an absolute $c>0$, where $\tau$ counts positive divisors. Indeed each positive $g\in G$ up to $M$ absent from $B=DE$ must have $g=d+g'$ with $g'\in G$ and $d>0$ in the support of $D$, canceling the constant-term contribution. Since $24g+1$ and $24g'+1$ are squares, their difference $24d$ is the product of the difference and sum of the nonnegative roots. Each positive factor choice for the difference determines at most one $g$.

For $j=\lfloor\log_2 M\rfloor$ sufficiently large, the denominator is at most $2^{4j/l_j}$. Indeed, for an integer at most $24M<2^{j+6}$, prime factors up to $2^{l_j/2}$ contribute at most $(j+7)^{\sqrt{j+2}}=2^{o(j/l_j)}$ to its divisor count. Larger primes counted with multiplicity number at most $2(j+6)/l_j$. Their contribution is at most $2^{2(j+6)/l_j}$ since $a+1\le 2^a$.

## 3. Uniform control after any prefix

Condition on arbitrary $X_1,\ldots,X_n$ and write $\mathbb E_n$ for expectation over the rest. Allow $n=0$. Suppose $N=2^i\ge(n+2)^{16}$. For $0\le s<t<N$, put $f_* = \max F$, $M=t+f_*$ and

$$
 B(q)=(1+q^{t-s})\sum_{f\in F}q^{f_*-f}.
$$

The coefficient of $X_h$ in the sign exponent of $Y_F(t)Y_F(s)$ modulo two is $[q^{M-h}]BP$. Here $B(0)=1$ and $B$ has at most $2(i+1)$ nonzero terms. If $t\ge N^{1/3}$, set $j=\lfloor\log_2 M\rfloor$. Then $i\le3(j+1)$ and $n\le M^{3/16}$. Section 2, after dropping at most $n+1$ fixed bits, gives at least $c'2^{j/2-4j/l_j}$ active unfixed bits for some $c'>0$ and all large $N$.

Every $1\le h\le M$ has $\rho_h\ge 2^{-1-j/2+8j/l_j}$ for large $j$. For $j(h)\ge j/2$ use $u_{j(h)}\ge8j/l_j$. For smaller bins use $\lfloor j(h)/2\rfloor\le j/4$. Since each active unfixed bit supplies the factor $1-2\rho_h$, we obtain

$$
 |\mathbb E_n Y_F(t)Y_F(s)|\le \exp(-c'2^{4j/l_j}).
$$

The right side is smaller than $N^{-3}$ for all sufficiently large $i$, uniformly in the indicated indices and prefix. The other pairs with $t<N^{1/3}$ number $O(N^{2/3})$. Each ordered pair can occur in at most $i+1$ intervals. Counting the diagonal separately gives

$$
 \left|\mathbb E_n U_{i,F}-(i+1)N\right|
 \ll (i+1)N^{2/3}.
$$

The implied constant can absorb the finitely many small scales. This estimates the departure of the **expectation** from the diagonal, without asserting pointwise cancellation for an arbitrary fixed mask.

## 4. Why the greedy procedure works

For $n=0$, Section 3 proves that the second sum in $V$ has finite expectation, since $\sum_{L\ge1}4^{-L}(2^L-1)<1$. The expected first sum is bounded by $\sum_{j\ge0}2^{-u_j}<\infty$ after grouping into bins. Every finite prefix has positive reference probability.

Write $A_n=\mathbb E_n V$ evaluated at the greedy prefix. At stage $n$ the selected conditional expectation of $V_n$ is at most the previous expectation of $V_n$, because the latter is the weighted average over the two choices. In the omitted tail the expected sparsity penalty and the diagonal contributions do not change. By Section 3 the remaining change in conditional expectation is at most

$$
 O\left(\sum_{i>I_n}\frac{2^{-i/3}}{(i+1)^3}\right)
 = O((n+2)^{-16/3}).
$$

Thus $A_n$ is uniformly bounded by telescoping. Each finite collection of potential terms eventually depends only on fixed bits and has total value at most this uniform bound. Nonnegativity now bounds the whole potential of the deterministic sequence.

For $h\le N$ the minimum weight is at least $N^{-1/2}2^{-O(\log N/\log\log N)}$, since $u_j=O(j/\log j)$ for large $j$. The first sum gives the claimed sparsity. Each $U_{i,F}$ is bounded by $O(4^L2^i(i+1)^4)$. For $i=\lceil\log_2 N\rceil$ large relative to $L$, decompose $[0,N)$ into at most $i+1$ aligned dyadic intervals. Cauchy–Schwarz gives

$$
 \left|\sum_{t<N}Y_F(t)\right|\ll 2^L\sqrt N(i+1)^{5/2}.
$$

Expanding the word indicator $2^{-L}\prod_{f=0}^{L-1}(1+(-1)^{w_f+b_{t+f}})$ finishes the proof.

## 5. Computability and limitations

All conditional expectations used by the algorithm are rational. Expand each square, compute the sign of the fixed part of each pair, then multiply $1-2\rho_h$ over the unfixed active bits. The maximum interval length at step $n$ is $2^{I_n}=O((n+2)^{16})$. The total number of candidate sets $F$ at a scale is $O(2^i)$ counting repetitions across lengths. An ordinary partition dynamic program modulo two through $2^{I_n}+I_n$ supplies all needed coefficients. Direct enumeration of intervals, pairs and bits takes polynomially many operations in $n$. Each probability product has a dyadic denominator of bit length $O(2^{I_n}(I_n+1))$. The additional factors $(i+1)^4$ have a common denominator dividing the product of these factors through $I_n$, also of polynomial bit length. Exact addition and comparison therefore take polynomial bit complexity in $n$. This is polynomial in the requested prefix length, not in its binary encoding length. No implementation or performance claim is intended.

Choosing the shifts is essential here. The argument gives no control over the potential after forcing every positive shift to be absent. Although the set of shifts has density zero, their XOR can change the output on a positive fraction of indices. Removing those changes would require a new argument.
