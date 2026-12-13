# 05 · Partition parity in dyadic progressions

| | |
| --- | --- |
| **Source** | Extends the global lower bound of L. Wang, *New lower bounds for even and odd values of the partition function* (2026), to a prescribed residue class. Related to the Parkin–Shanks prediction of equal frequencies. |
| **Status** | **Proposed theorem.** It awaits independent review. |
| **Lean** | None. The argument is not formalized. |
| **Computation** | The odd case uses a finite certificate. **The certificate files are not yet in this repository.** See below. |
| **Logs** | None yet |
| **Files** | [paper/Dyadic-Parity.pdf](paper/Dyadic-Parity.pdf), a three-page research note |

## Statement

Let $D$ be a power of two, let $0\le r<D$, and let $p(n)$ be the partition number. The note proposes

$$
\#\{0\le n<X : n\equiv r \pmod D,\ p(n)\equiv e \pmod 2\} \gg_D \frac{X^{3/4}}{\log X\,\log\log X}.
$$

- **Even values ($e=0$):** for every power of two $D$. This part is a paper argument only.
- **Odd values ($e=1$):** for every $D\le4096$. This part depends on a finite certificate of 8,188 prime pairs.

These bounds do not settle the Parkin–Shanks prediction that even and odd values occur equally often.

## Method

The note adapts Wang's prime-pair argument to a fixed progression. For primes $d,s$ it derives a parity identity, equation (1) in the note, from Faber polynomials of $\eta(24z)$ modulo 2. The prime classes are chosen so that every partition index in the identity lies in the class $r \bmod D$.

- **Even values:** one side of the identity has a dyadic limiting proportion, by Chebotarev in 2-power extensions. The other side has limiting proportion $4/9$, which is not dyadic. The mismatch forces even summands for a positive proportion of prime pairs.
- **Odd values:** one certified prime pair per residue class, with $R=1$, is enough. Chebotarev then supplies many comparable pairs.
- **Counting:** a multiplicity bound from Bellaïche, Green and Soundararajan turns many prime pairs into many distinct indices $n$.

## Missing certificate

The note refers to two files that are not in this repository yet:

- `seeds.txt`: 8,188 prime pairs that cover every class for $D=4,8,\ldots,4096$
- `seeds.py`: a verifier that checks primality, both congruences, and the sum $R$ by truncated Euler products

Until these files are added and CI checks them, the odd case ($e=1$) cannot be reproduced from this repository.

## Review status

This is an AI-assisted research draft. The proof and priority await independent review. Corrections are welcome: see [CONTRIBUTING.md](../../CONTRIBUTING.md).
