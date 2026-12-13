# A stress test for quadratic growth

**Scope.** This is a paper argument about independent fair signs. Partition parities are deterministic. No independence claim about them is made, and neither assertion about the random signs establishes an assertion about the partition limit.

Let $a_0,a_1,\ldots$ be independent signs taking each value $\pm1$ with probability $1/2$. Put $S(n)=\sum_{i<n}a_i$ and $F(N)=\sum_{n=1}^N S(n)^2$. All logarithms are natural.

**Proposition.** Almost surely $S(n)=o(n)$ and

$$
0<\frac{1}{256\log 24}
\le \limsup_{\substack{N\to\infty\\ N=2^j}}
\frac{F(2N)-4F(N)}{N^2\log\log N}
\le 16 .
$$

In particular every fixed bound $F(2N)\le 4F(N)+CN^2$ fails infinitely often in this model, even for a sample-dependent finite $C$. The expected excess is only $-N$ since $\mathbb E F(N)=N(N+1)/2$. The constants in the proposition are convenient bounds.

## Upper estimate

For a walk of $T$ steps,

$$
\Pr\left(\max_{n\le T}|S(n)|\ge x\right)\le 2e^{-x^2/(2T)}.
$$

Indeed on the event of first crossing $x$ at time $t$, the conditional mean of $e^{\lambda S(T)}$ given the walk up to time $t$ is at least $e^{\lambda x}$ for $\lambda>0$, by independence and $\cosh\lambda\ge1$. Sum over crossing times, use $\mathbb E e^{\lambda S(T)}=(\cosh\lambda)^T\le e^{T\lambda^2/2}$, and choose $\lambda=x/T$. The other sign contributes the second copy.

Take $N=2^j$, $T=2N$ and $x=\sqrt{8N\log j}$ for $j\ge2$. The probabilities are bounded by $2/j^2$. Summing over the tail shows that almost surely the maximum is eventually below this threshold. Thus $S(n)=o(n)$ by bracketing $n$ between $N$ and $2N$, and $F(2N)\le16N^2\log j$. Since $\log\log N=\log j+O(1)$ this proves the upper bound.

## Independent blocks forcing large excess

Take $N_m=2^{m^2}$, $N=N_m$ and $T_0=2N_{m-1}$. The upper estimate implies almost surely that eventually $\max_{t\le T_0}|S(t)|\le\sqrt N$, because $T_0/N=2^{2-2m}$. This condition on old signs will be used only after proving that the following fresh events recur.

Let $r=\lfloor\log m/\log24\rfloor$, $b=\lfloor N/(2r)\rfloor$ for sufficiently large $m$. Require the following conditions on the steps between times $T_0$ and $2N$.

1. From time $T_0$ through time $N$, the absolute displacement from $S(T_0)$ stays below $2\sqrt N$.
2. In each of $r$ consecutive blocks of $b$ steps starting at time $N$, the net displacement is at least $\sqrt{b/2}$.
3. From time $N+rb$ through $2N$, the absolute displacement from $S(N+rb)$ stays below $2\sqrt N$.

The first and third requirements each hold with probability at least $1-2e^{-2}$ by the maximal estimate. A sum $Z$ of $b$ fresh signs has $\mathbb E Z^2=b$ and $\mathbb E Z^4=3b^2-2b$. Since $\mathbb E[Z^2\mathbf1_{Z^2\ge b/2}]\ge b/2$, Cauchy–Schwarz gives $\Pr(Z^2\ge b/2)\ge1/12$. Symmetry gives the positive displacement with probability at least $1/24$.

Disjoint step sets give independence. The joint probability is at least $(1-2e^{-2})^2 24^{-r}\ge(1-2e^{-2})^2/m$. These events are independent over $m$ as well, so they recur almost surely. Indeed the probability of no successes over a finite range is at most the exponential of minus the sum of the probabilities there, which tends to zero for every fixed initial index.

On each sufficiently late success, $F(N)\le9N^2$. For $N+rb\le t\le2N$ we have

$$
S(t)\ge r\sqrt{b/2}-5\sqrt N
\ge (\sqrt{r/8}-5)\sqrt N
\ge\sqrt{rN/32}.
$$

Here $b\ge N/(4r)$ and the final estimate holds for all sufficiently large $r$. There are at least $N/2$ such terms beyond $N$. Consequently

$$
F(2N)-4F(N)\ge (r/64-27)N^2\ge rN^2/128
$$

eventually along these successes. As $\log\log N=2\log m+O(1)$ and $r\sim\log m/\log24$, the claimed lower bound follows.

## A weaker deterministic target for the actual partitions

For arbitrary signs a direct expansion gives the exact identity

$$
F(2N)-4F(N)=-N+2\sum_{0\le i<j<2N}
\bigl(2N-j-4\max(N-j,0)\bigr)a_i a_j .
$$

Each diagonal contributes one per occurrence. A pair $i<j$ occurs $2N-j$ times at scale $2N$ and $\max(N-j,0)$ times at scale $N$. For $a_i=(-1)^{p(i)}$ the pair product is the parity sign of the number of partitions of $j$ omitting part $j-i$. Removing one copy of that part counts the excluded partitions by $p(i)$.

Call the displayed weighted pair sum $W_N$, without the factor two. A sufficient target on dyadic $N$ is $W_N\le\eta(N)N^3$ for some $\eta(N)\to0$. Then $F(2N)/(2N)^3\le F(N)/(2N^3)+\eta(N)/4$, which forces the nonnegative normalized energy to vanish by iteration. The prefix bound in [ParkinShanks.lean](../lean/ParkinShanks/ParkinShanks.lean) then forces balance. This permits positive excursions of order $N^2\log\log N$ and much larger. The missing step is proving the one-sided cancellation estimate for partition parities.
