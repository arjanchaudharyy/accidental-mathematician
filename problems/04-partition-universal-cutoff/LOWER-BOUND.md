# Nine zeros, then 717,409

**Any universal cutoff must be at least ten.** This is a lower bound. This entry records the v0.3 experiment. The [subsequent proof](README.md) uses a different family to rule out every finite cutoff. We make no priority claim.

Let $p(n)$ count the unordered integer partitions of $n$, with $p(0)=1$. Ask whether there exists a fixed $K$ such that for **every** $m\ge2$ and $0\le r<m$,

$$
\left[\forall\,0\le k<K,\quad m\mid p(mk+r)\right]
\Longrightarrow
\left[\forall\, k\ge0,\quad m\mid p(mk+r)\right].
$$

The step and the divisor must be the same. The offset must be reduced. A bound depending on $m$ or $r$ does not answer this question.

## A counterexample to all cutoffs below ten

Take $m=1{,}434{,}818$ and $r=1{,}404{,}926$. For $k=0,\ldots,8$ the remainder is zero. Then

$$
p(14{,}318{,}288)\equiv717{,}409\pmod{1{,}434{,}818}.
$$

The [verification log](logs/lower-bound-check.txt) records every index. Here is why only ten parity bits are needed.

1. Write $m=2d$, where $d=717409=49\cdot11^4$. We have $24r-1=47d$. Every index is therefore 47 modulo 49 and 14031 modulo 14641.
2. Ramanujan's congruence modulo 49 and Atkin's theorem for powers of 11 imply that $d$ divides every term. Since $d$ is odd, the two possible remainders modulo $2d$ are 0 for even values and $d$ for odd ones.
3. Two different recurrences give the parities $0,0,0,0,0,0,0,0,0,1$. This proves the bound.

### Computing the bits

Write $E(q)=\prod_{j\ge1}(1-q^j)$ and $P(q)=1/E(q)$. Over the field with two elements $E(q)^2=E(q^2)$. Hence

$$
P(q)=E(q)P(q^2)=E(q)^3P(q^4).
$$

[Python](checks/parity.py) uses the first identity. By Euler's pentagonal theorem, $E$ modulo 2 has exponents 0 and $j(3j\pm1)/2$ for positive $j$. Insert zero bits between consecutive bits of the smaller prefix and XOR shifted copies at these offsets.

[Lean](lean/Cutoff/ParityRun.lean) uses the second identity. Jacobi's cube identity reduces $E^3$ to the series with exponents $T_j=j(j+1)/2$ for $j\ge0$. The signs disappear and $2j+1$ is odd.

- Start with the bit for $p(0)$. At stage $s$, store $w=4^s$ terms in reverse order. Bit $w-1-i$ holds the parity of $p(i)$.
- The masks in `scatter` space successive bits four positions apart. Each stage splits groups of $2j$ bits in half, moves the upper half by $3j$, and keeps the first $j$ positions of each $4j$-bit block. The additional shift by three sends bit $w-1-i$ to $4w-1-4i$.
- XOR right shifts by $T_j$ to form the next prefix. The loop through $3\cdot 2^s$ is sufficient since the last triangular number exceeds $4w-1$.
- The final stage would have $4^{11}=4194304$ bits. We discard 614731 unused low bits before the last convolution, keeping 3579573 entries. The shorter loop suffices because $T_{2676}=3581826$. To compute a final term at $n$, XOR the entries at $(n-T_j)/4$ for nonnegative integral indices. For $n\le14318288$ these indices are at most 3579572, and $T_{5352}>14318288$.

The [Python checker](checks/lower-bound-check.py) also compares all parity bits through 47724 against the exact integer recurrence.

## A second, smaller witness using full coefficients

At $(m,r)=(5390,4604)$ the first eight remainders are zero and the ninth is 2695. [Universal.lean](lean/Cutoff/Universal.lean) checks a packed inverse rather than using parity.

Set $B=2^{816}$ and $N=47725$. Truncate Euler's pentagonal expansion at $j=178$. The next exponent is $179\cdot536/2=47972\ge N$. Evaluating this polynomial at $B$ and multiplying by $\sum_{n<N}p(n)B^n$ gives 1 modulo $B^N$ by the formal product identity. All subtractions in the paired evaluation are nonnegative because the two positive powers for each even $j$ dominate the preceding negative pair.

There are no carries between digits. For $t=1/170$,

$$
\log P(e^{-t})=\sum_{j\ge1}\frac{1}{j(e^{jt}-1)}
\le \frac{\pi^2}{6t}.
$$

Positivity gives $\log p(n)\le nt+\pi^2/(6t)<561<816\log 2$ for $n<N$. Thus the packed sum lies in $[0,B^N)$ and its base-$B$ digits are exactly the partition numbers. Newton iteration provides a candidate inverse. Lean checks the multiplication directly and proves uniqueness of the reduced inverse.

## What would settle the negative direction?

Radu showed that every arithmetic progression contains an odd partition number. In any progression with $m=2d$ and odd $d$ already dividing every term, a cutoff $K$ forces an odd value **in the first K terms**. Consequently it would suffice to construct, for every $K$, one such progression starting with $K$ even values. The first odd value would automatically be a failure.

This remains unproved for this particular parity approach. Radu guarantees an odd value somewhere. His theorem provides no construction here of long initial runs. A heuristic treating parity as independent coin flips cannot replace this argument.

## Formal scope and reproduction

| Declaration | What Lean establishes |
| --- | --- |
| `PartitionBits.computed`, `Universal.parities` | Exact computation on the bit recurrence, with no external hypotheses |
| `Universal.nine_pass`, `Universal.at_least_ten` | The witness and lower bound given `JacobiPrefix` and `ClassicalPowers` |
| `Universal.certificate`, `Universal.witness` | Inverse certificate and digit tests for the smaller witness |
| `Universal.lower_bound` | The bound nine for sequences with the specified packed prefix |
| `Universal.early_odd`, `Universal.obstruction` | The general reduction using an explicit odd-value hypothesis |

The generating-series arguments above connect the computations to ordinary partitions on paper. Lean does not prove that bridge or the underlying classical theorems. Inspect [the declarations](../../verification/Audit.lean), [the proof](lean/Cutoff/Tenth.lean), [the reduction](lean/Cutoff/Delay.lean) and [the kernel log](../../verification/lean-log.txt).

From the repository root, run the following. The formal check uses large integers. Allow several minutes and preferably 16 GB RAM.

```sh
python3 problems/04-partition-universal-cutoff/checks/lower-bound-check.py
python3 problems/04-partition-universal-cutoff/checks/parity.py 14318288
./scripts/formal.sh
```

The exploratory script only considers selected odd parts $5^a11^b7^c$ with $c\le2$, and lists observed failures. Its horizon is a maximum coefficient index. Unreported progressions may be untested or inconclusive. The script makes no assertion that this search family is exhaustive.

## Literature check

- [Radu, An algorithmic approach to Ramanujan congruences](https://www.sfb013.uni-linz.ac.at/reports/2008/pdf-files/rep_08-09_radu.pdf) derives finite checks depending on the input. These do not give the universal constant sought here.
- [Radu, A proof of Subbarao's conjecture](https://www3.risc.jku.at/publications/download/risc_4509/subbrev.pdf), Theorems 1.2 and 1.3, discusses bounds for a first odd value and proves nonvanishing modulo 2 and 3.
- [Ramanujan, Congruence properties of partitions](https://ramanujan.sirinudi.org/Volumes/published/ram28.html) and [Atkin, Proof of a conjecture of Ramanujan](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/71DCFFC35C9742F396BD35FDC848BDE5/S0017089500000045a.pdf/proof-of-a-conjecture-of-ramanujan.pdf) supply the odd factors.
- [Baruah, Das and Sarma](https://arxiv.org/pdf/2207.10697), equation (1.11), gives Jacobi's identity. The [earlier classification](../03-partition-five-term-test/README.md) documents the extra powers-of-five progressions used in the exploratory search.

I found no direct statement of the exact uniform result in these sources. This is a project question, with no claim that it is a recognized open problem.

## Extended parity search

In v0.4 two independent C++ calculations found ten initial passes and a failure at index ten for $m=207968750$, $r=94452474$. The odd part $103984375=5^7\cdot11^3$ divides every term. Indeed, $r$ reduces to $77474=61849+15625$ modulo $78125$, a Watson shift, and to $721$ modulo $1331$, the inverse of 24. The two algorithms agree that $p(2174139974)$ is odd. Its remainder is therefore $103984375$.

[Jacobi scan](logs/scan12.txt) · [Euler check](logs/euler.txt). These are separate computations outside Lean. The scan tests 948 selected progressions. Its horizon is the largest coefficient index allowed, and it stops each progression at its first failure.

To reproduce on Linux with GCC and OpenMP, from the repository root run

```sh
python3 problems/04-partition-universal-cutoff/checks/scan.py 12000000000
g++ -O3 -std=c++17 -fopenmp -march=native problems/04-partition-universal-cutoff/checks/euler.cpp -o /tmp/partition-euler
OMP_NUM_THREADS=3 /tmp/partition-euler
```
