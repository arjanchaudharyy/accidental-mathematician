# How many first-failure indices occur?

This extension is a paper argument only. It uses the [two-page proof](paper/No-Cutoff.pdf), including its numbering, and the full quantifier over $\mu$ in [Chen, Du, Hou and Sun, Theorem 4.1](https://arxiv.org/pdf/1206.6642). The Lean development covers the prime construction.

Let $D$ consist of the nonnegative integers $j$ for which some $m\ge2$ and $0\le r<m$ have $m\mid p(mk+r)$ for all $0\le k<j$ and $m\nmid p(mj+r)$.

**Claim.** $D$ has lower natural density greater than $0.9824$.

## From a prime to a squarefree integer

Let $S>1$ be squarefree and coprime to 30. Use $b=239$. For every prime $Q\mid S$, we have $Q\ge7$, so equation (12) of Lovejoy and Ono applies and the proof of (3) works verbatim. The cutoff $Q>120$ in the note was convenient for the Lean statement and is unnecessary for the recurrence.

For each $Q\mid S$, take $L_Q$ supplied by Chen, Du, Hou and Sun with parameters $(Q,b,1,5)$. Let $L$ be the least common multiple of these integers and take $a=2L-1$. The theorem permits $\mu=L/L_Q$ separately for each $Q$. If $5\nmid x$ and $24y=5^a S^b x+1$, apply it with $n=(S/Q)^b x$. This is a positive 5-unit, so $Q^b\mid p(y)$. Multiplying over the distinct primes gives $S^b\mid p(y)$.

If $S\nmid x$, squarefreeness supplies a prime $Q\mid S$ with $Q\nmid x$. Now $Q\nmid (S/Q)^b x$, and (3) gives $A(S^b x)=0$. On the other hand, applying the second part of (3) once for each prime factor gives $A(19S^{b+1})=A(19)=1$.

Use $19S=120j+c$, $0<c<120$, $N=5^a S^b$, $m=5N$, $r=(Nc+1)/24$. As in the note, $S^2\equiv1\bmod24$ ensures integrality. Since $\gcd(S,120)=1$, the first multiple of $S$ among $120k+c$ is $19S$. Thus

$$
\lfloor 19S/120\rfloor\in D.
$$

## Counting distinct indices

For $0\le i<19$, consider all $1\le u<120$ with $\gcd(u,30)=1$ and $\lfloor19u/120\rfloor=i$. In order of increasing $i$, these sets are

$$
\{1\},\{7,11\},\{13,17\},\{19,23\},\{29,31\},\{37\},\{41,43\},\{47,49\},\{53\},\{59,61\},
$$

$$
\{67\},\{71,73\},\{77,79\},\{83\},\{89,91\},\{97,101\},\{103,107\},\{109,113\},\{119\}.
$$

For each such $u$, taking $S=120t+u$ with $t\ge1$ gives the **same** delay $19t+i$ whenever $S$ is squarefree. There are six singleton sets and thirteen pairs.

For fixed $u$, the density of $t$ giving a squarefree value is

$$
\alpha=\prod_{p\ge7}(1-p^{-2})=\frac{75}{8\pi^2},
$$

where the product is over primes. For a pair $u,v$, the density for which *both* are squarefree is $\beta=\prod_{p\ge7}(1-2p^{-2})$. Indeed $p^2$ divides $120t+u$ for one residue class modulo $p^2$, and the two forbidden classes are distinct since $0<|u-v|<49$. For a finite set of primes the counts follow by the Chinese remainder theorem. To pass to all primes, among $t\le T$ the proportion missed by stopping at $p\le H$ is at most

$$
2\sum_{n>H} n^{-2} + 2\sqrt{120T+120}/T.
$$

Take $T\to\infty$ first, then $H\to\infty$. This also proves existence of both densities.

The classes $19t+i$ are disjoint across $i$. Inclusion-exclusion in each paired class and $\beta\le\alpha^2$ now give

$$
\liminf_{X\to\infty}\frac{|D\cap[1,X]|}{X}
\ge \frac{6\alpha+13(2\alpha-\beta)}{19}
\ge \frac{32\alpha-13\alpha^2}{19}
>0.9824.
$$

This counts attainable first-failure indices, not the fraction of moduli with late failures. It does not assert that every index occurs.
