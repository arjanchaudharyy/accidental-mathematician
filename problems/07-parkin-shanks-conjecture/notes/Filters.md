# Partition parity under finite sums of shifts

**Research draft for review.** This is a paper argument. The cited number-theoretic estimates and the full deduction have not been checked in Lean. Priority is unconfirmed.

Let $p(n)$ count ordinary partitions, with $p(0)=1$ and $p(n)=0$ for $n<0$. For any fixed nonempty finite set $H$ of nonnegative integers, let

$$
b_H(n)=\sum_{h\in H}p(n-h)\pmod 2 \in\{0,1\}.
$$

**Claim.** For every residue $a$ modulo 8 and both $e=0,1$,

$$
\#\{0\le n<X:n\equiv a\pmod8,\ b_H(n)=e\}
\gg_H \frac{\sqrt X}{\log\log X}.
$$

For $H=\{0,h\}$ with $h>0$, both matches and mismatches between $p(n)$ and $p(n-h)$ occur at least this often in every class. For general $H$ containing 0, no fixed binary linear prediction from the past can have fewer than this order of errors, even on one class. Adding a constant to the prediction exchanges the two outcomes.

The bound is sublinear. It gives no limiting proportion and leaves Parkin–Shanks open. The dependence on $H$ matters, since the auxiliary arithmetic progression can have very large modulus.

## 1. A coefficient supported on a quadratic form

Work in $\mathbb F_2[[q]]$. Set

$$
E(q)=\prod_{j\ge1}(1-q^j),\qquad P(q)=1/E(q)=\sum_{n\ge0}p(n)q^n,\qquad C=qE(q^{24}).
$$

Euler's pentagonal theorem gives $C=\sum_{u>0,\ (u,6)=1}q^{u^2}$ since $24j(3j-1)/2+1=(6j-1)^2$ for $j\in\mathbb Z$. Jacobi's identity $E(q)^3=\sum_{j\ge0}(-1)^j(2j+1)q^{j(j+1)/2}$ gives $C^3=\sum_{k>0,\ k\text{ odd}}q^{3k^2}$. By Frobenius,

$$
C^7=C^3C^4
=\sum_{\substack{k>0\ {\rm odd}\\u>0,\ (u,6)=1}} q^{3k^2+4u^2}.
$$

Two properties of $c(t)=[q^t]C^7$ will be used, with negative indices interpreted as zero.

* If $\ell\equiv7\pmod{24}$ is prime, then $c(\ell)=1$ by [Charlton, Mauth and Medvedovsky, Proposition 6.1](https://arxiv.org/pdf/2411.17638). Their $C=\eta(3z)^8$ is $qE(q^{24})$ modulo 2 by Frobenius.
* If an odd prime $r\equiv2\pmod3$ divides a positive $t$ exactly once, then $c(t)=0$. Indeed, $r\mid 3k^2+(2u)^2$ would imply $r\mid k,2u$. Otherwise $-3$ would be a square modulo $r$, giving a root of $x^2+x+1$ and hence a nontrivial cube root of unity in $\mathbb F_r$. This contradicts $3\nmid r-1$. Both coordinates being divisible by $r$ would force $r^2\mid t$.

## 2. Isolating one shift

First suppose $0\in H$. Set $B(q)=\sum_{h\in H}q^h$ and $D(q)=B(q)P(q)$. Its coefficients are $b_H(n)$. Fix $0\le a<8$. For each $h\in H$ with $h>0$ choose a distinct odd prime $r_h\equiv2\pmod3$ not dividing $24h$. Impose the conditions

$$
\ell\equiv7+24a\pmod{192},\qquad
\ell\equiv24h+r_h\pmod{r_h^2}\quad(0<h\in H).
$$

All prescribed classes are units. The Chinese remainder theorem gives a single reduced class for a fixed modulus. By the prime number theorem in arithmetic progressions, $\gg_H X/\log X$ primes $\ell\in[X,2X]$ meet the conditions for all sufficiently large $X$. For each, $c(\ell)=1$ and every $c(\ell-24h)$ for $h>0$ vanishes by the second property. Thus for $n=(\ell-7)/24$,

$$
1=[q^n]B(q)E(q)^7=[q^n]D(q)E(q)^8.
$$

Since $E(q)^8=E(q^8)$, at least one contributing term gives $n=d+8g$, where $b_H(d)=1$ and $g$ is a generalized pentagonal number. In particular $d\equiv a\pmod8$ and $0\le d<X$. Writing $24g+1=u^2$ gives

$$
2\ell=48d-2+(4u)^2.
$$

The possibility $d=0$ costs at most $O(\sqrt X)$ primes, since then $\ell=8u^2-1$. Discard those primes.

## 3. Counting distinct indices

Let $\mathcal A=\{48d-2:1\le d\le X/12,\ d\equiv a\pmod8,\ b_H(d)=1\}$. It lies in $[1,4X]$ and contains the required translate for each retained prime, since $d\le n< X/12$. Apply [Bellaïche, Green and Soundararajan, Theorem 2](https://arxiv.org/pdf/1704.07440) with multiplier 2 and upper limit $4X$. For $A=|\mathcal A|$ this gives

$$
\frac{X}{\log X}\ll_H
\frac{\sqrt X}{\log X}
\left(A\log\log X + A^{1/2}X^{1/4}\right).
$$

If the first term in parentheses supplies at least half the required lower bound, then $A\gg_H\sqrt X/\log\log X$. Otherwise $A\gg_H\sqrt X$. This proves the desired lower bound for ones.

## 4. Getting both values in each class

Repeat the ones bound for the nonzero polynomial $(1+q^8)B(q)$, which still has constant term 1. Its coefficient after multiplication by $P$ equals $b_H(d)+b_H(d-8)$ modulo two. Discard $d<8$. Each remaining one gives two indices in the same class with opposite values, both in $[0,X)$. Each index belongs to at most two such pairs. This proves the claim for both values.

Finally if $h_0=\min H>0$, use $H'=\{h-h_0:h\in H\}$ and apply the result to class $a-h_0$ with bound $X-h_0$, since $b_H(n)=b_{H'}(n-h_0)$ for $n\ge h_0$. This covers every fixed nonempty $H$.
