# 03 · Five terms settle the first 32,895 partition progressions

| | |
| --- | --- |
| **Source** | A question from this project's partition search. See [search/](search). |
| **Status** | **Proved for steps 2–256.** The first five terms decide every case. All 20 survivors follow from classical congruences. |
| **Lean** | The finite classification is checked against Euler's recurrence. The step to all indices uses the classical congruences as explicit hypotheses. |
| **Computation** | Independent coin-change DP, plus the reproducible search baseline |
| **Logs** | [Check output](logs/check.txt) · [Search baseline](search/baseline/report.md) · [Lean log](../../verification/lean-log.txt) |
| **Files** | [lean/](lean) library `FiveTerm` · [checks/](checks) · [search/](search) |

Let $p(n)$ count unordered integer partitions, with $p(0)=1$. For integers $2\le m\le256$ and $0\le r<m$, these statements are equivalent.

1. $m\mid p(mk+r)$ for $k=0,1,2,3,4$.
2. $(m,r)$ appears in the table below.
3. $m\mid p(mk+r)$ for every integer $k\ge0$.

**Five is sharp for this range.** The first four remainders for $(196,187)$ are zero. The fifth is $p(971)\bmod196=49$. The other last-minute failure is $(55,54)$ with remainder 20. The cutoff depends on the modulus range. We make no priority claim.

## The entire shortlist

| Step and modulus | All surviving offsets | Reason |
| ---: | --- | --- |
| 5 | 4 | Ramanujan |
| 7 | 5 | Ramanujan |
| 11 | 6 | Ramanujan |
| 25 | 24 | Watson, or the expansion below |
| 35 | 19 | 4 mod 5 and 5 mod 7 |
| 49 | 19, 33, 40, 47 | Ramanujan's 7-dissection and Jacobi |
| 55 | 39 | 4 mod 5 and 6 mod 11 |
| 77 | 61 | 5 mod 7 and 6 mod 11 |
| 121 | 116 | $24\cdot116=23\cdot121+1$ |
| 125 | 74, 99, 124 | Watson's central and shifted progressions |
| 175 | 124 | 24 mod 25 and 5 mod 7 |
| 245 | 19, 89, 194, 229 | 4 mod 5 and respectively 19, 40, 47, 33 mod 49 |

Every survivor follows from known mathematics. For example, $24\cdot99=19\cdot125+1$. Watson's two shifts at exponent three are $99\pm25$. Checking only the inverse of 24 would miss both of them.

## Proof

**1 implies 2.** Compute the first 1,280 partition numbers by Euler's pentagonal recurrence. Start at 1 and set values at negative indices to zero. For positive $n$ sum the two terms at offsets $j(3j\pm1)/2$ with sign $(-1)^{j+1}$ for $1\le j\le30$. The next offset is 1,426. This covers every index since $4\cdot256+255=1279$. Reject each pair at its first nonzero remainder.

| First failing k | 0 | 1 | 2 | 3 | 4 | Passed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Pairs | 32,520 | 331 | 20 | 2 | 2 | 20 |

[Lean](lean/FiveTerm/Partitions.lean) checks every recurrence equation and every row of this search. [An independent checker](checks/check.py) instead builds the generating product through degree 16,383 by adding one part size at a time. Ascending indices allow any multiplicity of the new part. It compares every [CSV record](search/baseline/witnesses.csv), including 64 terms for survivors, and regenerates the packed coefficient data in memory.

**2 implies 3.** Use the classical congruences for 5, 7, 11 and 121. For the remaining prime powers write $E_d=\prod_{j\ge1}(1-q^{dj})$ and $E=E_1$. All congruences below are coefficientwise. The constant term of each product is 1, so division is legitimate.

By Hirschhorn and Hunt (1.4) and (5.1), the first coefficient in their second vector is $63\cdot25$ and every later one is divisible by 125. Thus

$$
\sum_{n\ge0}p(25n+24)q^n
\equiv 63\cdot25 E_5^6/E^7
\equiv 75 E_5^4 E^3 \pmod{125}.
$$

The second step uses $E^5\equiv E_5\pmod5$ twice after factoring out 25. Likewise Ramanujan's identity gives

$$
\sum_{n\ge0}p(7n+5)q^n
=7 E_7^3/E^4+49q E_7^7/E^8
\equiv 7 E_7^2 E^3 \pmod{49}.
$$

Jacobi gives $E^3=\sum_{j\ge0}(-1)^j(2j+1)q^{j(j+1)/2}$. For $d=5,7$, the other factor has exponents divisible by $d$. Check $j$ modulo $2d$. For $d=5$, triangular residues 2, 3, 4 can contribute only with $5\mid 2j+1$. For $d=7$, the analogous residues are 2, 4, 5, 6. Substituting $n=dk+i$ yields the listed offsets for 125 and 49. The first expansion also gives divisibility by 25 for every $n$.

For each composite with two distinct prime divisors, reduce the index modulo the two coprime factors shown in the table. Both divide the partition number, so their product divides it. **3 implies 1** by restriction.

## Where five tests first fail

The largest initial range on which five tests suffice ends at **374**. For $257\le m\le374$ the independent checker finds just one pair that passes five tests, $(275,149)$. It works forever because $149\equiv24\pmod{25}$ and $149\equiv6\pmod{11}$, and $275=25\cdot11$. At $m=375$, the progression with $r=124$ breaks the rule.

| $k$ | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Index | 124 | 499 | 874 | 1,249 | 1,624 | 1,999 |
| Remainder mod 375 | 0 | 0 | 0 | 0 | 0 | 125 |

The factor 125 always divides these terms by Watson's shifted congruence. The factor 3 is the one that fails. The extended scan and this counterexample are computational results in [Python](checks/check.py). Lean checks the all-index reduction for 275 in `extra275`. Its exhaustive finite classification ends at 256.

## What the Lean kernel checks

[PartitionProof.lean](lean/FiveTerm/PartitionProof.lean) separates the finite and infinite claims.

- `tabulated` verifies the generated table against the recurrence. `finite_exact` checks the equivalence between five tests on this table and membership in the list, with no number-theoretic hypotheses. The packed data use 32 slots of 128 bits per block. Only indices below 1,280 are used.
- `shortlist` and `four_fail` apply to any sequence satisfying `EulerPrefix`. The kernel checks that such a sequence agrees with the table on this range.
- `power125` and `power49` prove the triangular-residue argument given coefficient expansions. `Expansion` records a signed finite sum with the required support plus an integer multiple of the modulus. It discards the precise coefficients of the auxiliary product.
- `all_twenty` combines the prime powers for arbitrary indices. `five_iff` needs both `EulerPrefix` and `Inputs`. The latter contains four classical congruences and the two coefficient expansions. The bridge from combinatorial partitions to Euler's recurrence, the classical congruences and the generating series identities are external mathematics. This is a **conditional** Lean proof of the infinite statement.

Run `./scripts/formal.sh` and `python3 problems/03-partition-five-term-test/checks/check.py` from the repository root. Use `--write` only to regenerate the table after an intentional edit.

## Sources

- [Ramanujan, Congruence properties of partitions](https://ramanujan.sirinudi.org/Volumes/published/ram28.html) lists the classical residues including all four modulo 49.
- [Atkin, Proof of a conjecture of Ramanujan](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/71DCFFC35C9742F396BD35FDC848BDE5/S0017089500000045a.pdf/proof-of-a-conjecture-of-ramanujan.pdf) covers powers of 11.
- [Hirschhorn and Hunt, A simple proof of the Ramanujan conjecture for powers of 5](https://web.maths.unsw.edu.au/~mikeh/webpapers/paper17.pdf), equations (1.1), (1.2), (1.4), (5.1).
- [Baruah, Das and Sarma, Witness identities for three Ramanujan congruences](https://arxiv.org/pdf/2207.10697), equations (1.7)–(1.11) and the argument immediately following.
