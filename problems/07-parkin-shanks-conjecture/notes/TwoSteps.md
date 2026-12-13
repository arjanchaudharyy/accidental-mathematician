# Two consecutive balanced inputs can be followed by a biased output

The Euler map has a small periodic input whose first two stages look balanced. The third stage has a persistent bias. This rules out a uniform scale estimate even if one requires that the input was itself obtained by applying the Euler map to a balanced series.

Work in $\mathbb F_2[[q]]$. Put $E(q)=\prod_{m\ge1}(1-q^m)$ and $Lg(q)=E(q)g(q^2)$. For any binary series $g=\sum g_nq^n$, define

$$
S_g(N)=\sum_{0\le n<N}(-1)^{g_n},\qquad F_g(N)=\sum_{t=1}^N S_g(t)^2.
$$

**Proposition.** For $f=(1+q^3)/(1-q^4)$, or any finite modification of its coefficients,

$$
S_f(N)=O(1),\quad S_{Lf}(N)=O(\sqrt N),\quad
S_{L^2f}(N)=N/4+O(\sqrt N).
$$

In particular $F_f(N)=O(N)$, $F_{Lf}(N)=O(N^2)$ and $F_{L^2f}(N)=N^3/48+O(N^{5/2})$. The constants can depend on the modification.

## Tracking residue masks

Initially take the unmodified $f$, which has bits $1,0,0,1$ repeated. Frobenius gives

$$
Lf=E(q)\frac{1+q^6}{1-q^8},\qquad
L^2 f=E(q)^3\frac{1+q^{12}}{1-q^{16}}.
$$

We use [Euler's pentagonal number theorem and Jacobi's identity](https://dlmf.nist.gov/27.14) modulo two. The support of $E$ starts with $g_0=0$ and continues with $g_{2m-1}=m(3m-1)/2$ and $g_{2m}=m(3m+1)/2$ for $m\ge1$. The support of $E^3$ consists of $T_j=j(j+1)/2$, $j\ge0$.

For increasing exponents $h_j$ starting at zero, consider the series

$$
\sum_{j\ge0} q^{h_j}\frac{1+q^b}{1-q^M},\qquad 0<b<M.
$$

Start with the empty subset of residues modulo $M$. At $h_j$, toggle both $h_j$ and $h_j+b$ modulo $M$. Then throughout $h_j\le n<h_{j+1}$ the coefficient is one exactly when the current set contains $n\bmod M$. The second toggle is valid even at the start of the interval. If $n\ge h_j$ and $n\equiv h_j+b\pmod M$, then $n-h_j$ is a nonnegative integer congruent to $b$, so it is at least $b$. Thus the two toggles cannot count the shifted contribution early.

If $w_j$ residues are set, the number of ones in that interval equals $(h_{j+1}-h_j)w_j/M+O(M)$ by counting full periods and the remaining partial period.

## First step

Use $(h_j,M,b)=(g_j,8,6)$. Replacing $m$ by $m+8$ changes $m(3m\pm1)/2$ by $24m+96\pm4$, which is **4 modulo 8**. Thus the exponents in the next 16 indices are actually translated by 4. The set returns to empty after 16 pairs of toggles, so its sizes repeat despite the translation. The first 16 sizes are

$$
(2,4,4,6,4,4,6,4,6,4,4,6,4,4,2,0).
$$

The sizes sum to 32 on the even indices and 32 on the odd indices. The interval lengths are $j+1$ at even $j$ and $(j+1)/2$ at odd $j$. Hence each group of 16 intervals of indices $j=16k,\ldots,16k+15$ contains

$$
\frac{16k}{8}(32+32/2)+O(1)=96k+O(1)
$$

ones in $16k(8+8/2)+O(1)=192k+O(1)$ positions. There are $O(\sqrt N)$ intervals through $N$, each of length $O(\sqrt N)$. Summing and allowing for a partial final group gives $N/2+O(\sqrt N)$ ones.

## Second step

Use $(h_j,M,b)=(T_j,16,12)$. Now $T_{j+32}-T_j=32j+528$ is divisible by 16. The set returns to empty after 32 pairs of toggles, with the following size list appearing twice:

$$
(2,4,6,8,8,8,8,8,8,8,8,8,6,4,2,0).
$$

The sum over 32 indices is 192. Since the interval lengths are $j+1$, a group starting at $j=32k$ has $32k\cdot192/16+O(1)$ ones in $32k\cdot32+O(1)$ positions. As above the total number of ones is $3N/8+O(\sqrt N)$.

## Finite changes and the conjecture

Changing $f$ by a polynomial $B$ changes the next two stages by $E(q)B(q^2)$ and $E(q)^3B(q^4)$. Each has only $O_B(\sqrt N)$ possible nonzero coefficients below $N$ by the supports above. This proves the discrepancy estimates, and summing their squares gives the energy estimates.

In particular $F_{L^2f}(2N)-4F_{Lf}(N)=N^3/6+O(N^{5/2})$. One may replace any fixed finite prefix of $f$ by the true partition parity series $P$. Since $LP=P$ and $L$ doubles the order of a nonzero difference, the next two stages then agree with $P$ for at least twice and four times that prefix length. The example is still not the partition sequence. It shows why knowing two successive energy bounds and arbitrarily long fixed initial data cannot replace the global fixed-point condition.

Run `python3 two_steps.py` for the finite residue calculations and a check against truncated Euler products. This is a paper argument with a finite Python check.
