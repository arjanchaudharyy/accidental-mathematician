# A barrier for one or two prime-pair identities

**Scope.** This is a paper argument about binary linear constraints. It gives no counterexample to Parkin–Shanks. The constructed binary sequences only imitate the constraints specified below. They need not obey Euler's recurrence.

## Statement

Fix a set $A$ of one or two powers of two, each at least 4. For $a\in A$ and an unordered pair of primes $d,s>3$ with $\max(d,s)\le 2\min(d,s)$ and $d+s\equiv a\pmod{24}$, impose the following equation on a sequence $f(n)\in\mathbb F_2$.

$$
\sum_{u\in U,\,au^2<s}
 f\left(\frac{d(s-au^2)+1}{24}\right)
+
\sum_{u\in U,\,au^2<d}
 f\left(\frac{s(d-au^2)+1}{24}\right)
=b_a(d,s),
\qquad U=\{u\ge1:\gcd(u,6)=1\}.
$$

The right sides are fixed bits. These include the constraints in [Wang, Proposition 3.1](https://arxiv.org/abs/2611.10899) with $a=4,16$ on the prime classes used there, and the corresponding right sides in the [dyadic draft](../../05-partition-parity-dyadic/paper/Dyadic-Parity.pdf) for any two fixed powers. We can take any subset of the displayed rows.

**Claim.** Suppose a sequence $f_0$ satisfies the chosen equations. Given any reference sequence $g$ and any finite prefix length $L$, there is a solution $f$ agreeing with $f_0$ on that prefix and satisfying

$$
\#\{0\le n<X:f(n)\ne g(n)\}=O_{A,L}(X/\log^2 X).
$$

Thus even the exact equations with their true right sides allow every prescribed limiting density. In particular the choice $g=0$ gives a density-zero solution, and $g=1$ a density-one solution. In either case the absolute prefix imbalance is asymptotic to $N$, and the sum of its squares through $N$, divided by $N^3$, tends to $1/3$.

## 1. An intrinsic height

The indices are positive integers since $u^2\equiv d^2\equiv s^2\equiv1\pmod{24}$ and $d+s\equiv a\pmod{24}$. In every occurrence of an index $n$, write $24n-1=\ell t$ with outer prime $\ell$ and $t=\ell^*-au^2>0$ for the other prime $\ell^*$. Since $t<2\ell$, we have $\ell>\sqrt{(24n-1)/2}$. Two distinct possible outer primes both divide $24n-1$, and their product exceeds $(24n-1)/2$. Hence their product must equal $24n-1$.

It follows that the unordered factor pair $\{\ell,t\}$ is determined by $n$, even if the index occurs for different exponents. Define its height $H(n)=\ell+t$. This equals $d+s-au^2$ in the given row. For fixed height there are only finitely many indices, since a pair of positive integers with that sum has bounded product.

Set $h=d+s-a$ for each row. All its indices have height at most $h$. For $h>6\max A$, the smaller prime exceeds $2a$ by comparability, so both terms with $u=1$ occur. These are precisely the two top indices at height $h$. They are distinct because $d=s$ is impossible by reduction modulo 4. Every other term has strictly lower height.

## 2. The graph at the top of each height

At each height $h>6\max A$, form a graph on its indices with one edge for the two top indices of each row of height $h$. Since $h\equiv0\pmod{24}$ and $24n-1$ is coprime to 3, the unordered factor pair contains exactly one integer $x$ congruent to 1 modulo 3. Use $x$ as a vertex label. It determines $n$ through $24n-1=x(h-x)$.

The top pairs are $\{d,s-a\}$ and $\{s,d-a\}$. Their labels $x,y$ obey one of two rules.

- If $a\equiv1\pmod3$, then $d,s\equiv2\pmod3$, so the labels are $s-a,d-a$ and $x+y=h-a$.
- If $a\equiv2\pmod3$, then $d,s\equiv1\pmod3$, so the labels are $d,s$ and $x+y=h+a$.

Thus for each exponent there is a constant $C_a=h\pm a$ and an edge from $x$ can only go to $C_a-x$. Each color is a matching. The two labels and exponent recover the unordered prime pair, so there are no duplicate edges. Distinct exponents give distinct constants.

A single matching is a forest. With two colors, any cycle would alternate colors. Every two successive steps starting in the same color translate the label by the same nonzero integer $C_{a'}-C_a$. Iteration cannot return to the starting label. Hence this graph too is a forest.

## 3. Solve the constraints and count changes

Choose $h_0>\max(6\max A,24L+1)$. On all indices of height at most $h_0$ use $f_0$. This covers all rows with $h\le h_0$. It also covers every occurring index in the prefix since $\ell+t\le\ell t+1=24n$. Use the prescribed prefix on nonoccurring indices below $L$, and $g$ elsewhere on nonoccurring indices.

Process larger heights in increasing order. The terms of lower height have already been assigned, leaving a prescribed sum of the two endpoint bits on each edge. Root each tree at any vertex. Give its root the reference value $g$ and propagate along the edges. This always succeeds, including on isolated vertices. Thus only top indices and a fixed finite initial set can differ from $g$.

At a top index $n<X$ we have $24n-1=d(s-a)$ or $s(d-a)$. Both primes exceed $2a$, so $ds<48X$. Comparability gives $d,s<\sqrt{96X}$. By the prime counting upper bound $\pi(T)\ll T/\log T$, there are $O(X/\log^2 X)$ possible ordered prime pairs. Each gives at most two top indices per exponent. This proves the claim.

## Consequence for a proof strategy

In the application one takes $f_0(n)=p(n)\bmod 2$. Any finite prefix can be built into the model. A proof of balance must use more information than one or two of these comparable-prime families. The forest argument makes no assertion about three or more exponents, other prime ranges, or the complete modular structure of the partition function.

The two-color restriction is material. At height 456 the three exponents 4, 16 and 64 already give the cycle

$$
175\xrightarrow{4}277\xrightarrow{16}163\xrightarrow{64}229
\xrightarrow{4}223\xrightarrow{16}217\xrightarrow{64}175 .
$$

The respective prime pairs are $(179,281),(293,179),(227,293),(233,227),(239,233),(239,281)$. Adding all six equations eliminates every top variable and imposes a relation at lower heights. This defeats the forest argument and does not settle what three families imply.

## Allowing the two exponents to vary with height

The same argument permits an infinite choice of exponents overall if each height h uses at most two distinct powers of two and each of those powers satisfies 6a < h for all sufficiently large h. Assume there are only finitely many exceptional rows below that threshold, including rows of nonpositive height. The graph proof is local to one height. For counting edits, the two primes in a large top row still exceed 2a, and are bounded by the square root of 96X. For each pair there are now at most O(log X) possible exponents. Hence the edit bound becomes O(X/log X), still of zero density. This modification cannot cover the displayed six-cycle.
