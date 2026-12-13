# A dyadic criterion for Parkin–Shanks

This note proves an equivalence. The required lower estimate for the weighted count is open in this work.

Let $p(n)$ count ordinary partitions, including $p(0)=1$. Set $a_i=(-1)^{p(i)}$ and $S(t)=\sum_{0\le i<t}a_i$. The Parkin–Shanks conjecture is $S(t)=o(t)$, since $S(t)$ is the number of even values minus the number of odd values in the first $t$ places.

For even $N=2H>0$, let $B_h(N)$ count indices $h\le i<N$ for which the number of partitions of $i$ **omitting part $h$** is odd. Define

$$
T_N=\sum_{h=1}^{H-1}(H-h) B_h(N).
$$

**Criterion.** Parkin–Shanks holds if and only if $T_N/N^3\to5/96$ along $N=2^j$ as $j\to\infty$. A matching asymptotic lower bound alone suffices.

## Exact identity

For fixed $N$, put $x_i=a_i$ for $0\le i<N$ and $x_i=0$ otherwise. Sum the squares of all overlapping windows of length $H$, including the partial windows at both ends.

$$
E_N=\sum_{k=1-H}^{N-1}\left(\sum_{j=0}^{H-1}x_{k+j}\right)^2.
$$

Deleting one copy of part $h$ from partitions containing it is a bijection onto partitions of $i-h$. Thus the omitted-part count equals $p(i)-p(i-h)$, so $B_h(N)$ counts the pairs of opposite signs at distance $h$. On expanding the squares, each index contributes to $H$ diagonal terms, and each unordered pair at distance $h<H$ occurs in $H-h$ windows with coefficient two. Consequently

$$
\begin{aligned}
E_N &= NH+2\sum_{h=1}^{H-1}(H-h)(N-h-2B_h(N))\\
    &= NH^2-\frac{H^3-H}{3}-4T_N\\
    &= \frac{5N^3}{24}+\frac N6-4T_N.
\end{aligned}
$$

In particular $T_N\le 5N^3/96+N/24$, and the target limit is equivalent to $E_N=o(N^3)$ along powers of two.

## Why dyadic samples suffice

If $S(t)=o(t)$, then $\max_{0\le t\le N}|S(t)|=o(N)$ by splitting off any fixed initial segment. Every window is a difference of two such prefixes. There are fewer than $2N$ windows, giving $E_N=o(N^3)$.

Conversely let $M=\max_{0\le t\le H}|S(t)|$, attained at $t_0$. Since $S(0)=0$ and each step has magnitude one, $t_0\ge M$. For every integer $0\le i<M/2$ we have $|S(t_0-i)|\ge M/2$. Every prefix of length 1 through $H$ is one of the left boundary windows. Therefore $E_N\ge M^3/8$. The dyadic estimate implies $M=o(N)$, and for every positive integer $t$ there is a power of two $N$ with $N/4<t\le N/2$. Hence $|S(t)|/t\le4M/N\to0$.

## What an elementary lower bound gives

Write $m$ for the smaller of the two parity counts at $N=2H$. Among $t$ positions of one sign the total weight of same-sign pairs is at most $F(t)=\sum_{h=1}^{H-1}(H-h)\max(t-h,0)$, since the distance between the $i$th and $(i+h)$th positions is at least $h$. Subtracting the two within-sign weights from the total gives

$$
T_N\ge F(N)-F(m)-F(N-m)
=\frac{Hm(H-m)}2+\frac{m^3-m}{6}.
$$

Two consecutive constant-sign blocks attain this bound. Even when $m=H$ the right side is only $(H^3-H)/6$. A proof via this criterion requires additional control of how the two signs are distributed through the sequence.

## Reproduction

Run `python3 energy.py` in this directory and compare with [energy.txt](../logs/energy.txt). The script computes parity bits from Euler's pentagonal series $E(q)=\prod_{j\ge1}(1-q^j)$ using $P(q)=E(q)P(q^2)$ over the field of two elements, where $P=1/E$. It checks these bits against ordinary integer partition counts, checks omitted-part counts directly at small sizes, and verifies the identity on all binary sign strings of even length up to 12. Large $T_N$ values are obtained from the exact window identity. At $N=2^{20}$ the measured ratio is $0.052083255274$ after rounding. Finite agreement gives no error bound for the limit.
