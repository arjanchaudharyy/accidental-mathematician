# 05 · Partition parity in dyadic progressions

| | |
| --- | --- |
| **Source** | Extends the global lower bound of L. Wang, *New lower bounds for even and odd values of the partition function* ([arXiv 2611.10899](https://arxiv.org/abs/2611.10899)), to a prescribed residue class. Related to the [Parkin–Shanks conjecture](../07-parkin-shanks-conjecture/README.md). |
| **Status** | **Proposed theorem.** The asymptotic argument and its novelty await independent review. |
| **Lean** | [Mismatch.lean](lean/Mismatch.lean) proves the finite counting inequality used in the even case. It needs only Std. The limiting densities, prime estimates and modular identities are not formalized. |
| **Computation** | [seeds.py](certificate/seeds.py) verifies all 8,188 prime-pair certificates for the odd case, independently of the search that found them |
| **Logs** | [Certificate audit](certificate/summary.txt) · [Lean axiom report](logs/mismatch-lean.txt). CI regenerates both. |
| **Files** | [paper/](paper) three-page argument and LaTeX source · [certificate/](certificate) seeds and verifier · [lean/](lean) · [ALL-POWERS-PLAN.md](ALL-POWERS-PLAN.md) speculative extension |

## Statement

Let $D$ be a power of two, let $0\le r<D$, and let $p(n)$ be the partition number. The note proposes

$$
\#\{0\le n<X : n\equiv r \pmod D,\ p(n)\equiv e \pmod 2\} \gg_D \frac{X^{3/4}}{\log X\,\log\log X}.
$$

- **Even values ($e=0$):** for every power of two $D$. This part is a paper argument only.
- **Odd values ($e=1$):** for every $D\le4096$. This part depends on a [finite certificate](certificate/seeds.txt) of 8,188 prime pairs. CI checks the certificate on every push.

These bounds do not settle the Parkin–Shanks prediction that even and odd values occur equally often.

## Method

The note adapts Wang's prime-pair argument to a fixed progression. For primes $d,s$ it derives a parity identity, equation (1) in the note, from Faber polynomials of $\eta(24z)$ modulo 2. The prime classes are chosen so that every partition index in the identity lies in the class $r \bmod D$.

- **Even values:** one side of the identity has a dyadic limiting proportion, by Chebotarev in 2-power extensions. The other side has limiting proportion $4/9$, which is not dyadic. The mismatch forces even summands for a positive proportion of prime pairs.
- **Odd values:** one certified prime pair per residue class, with $R=1$, is enough. Chebotarev then supplies many comparable pairs.
- **Counting:** a multiplicity bound from Bellaïche, Green and Soundararajan turns many prime pairs into many distinct indices $n$.

## Details

This draft proposes a lower bound of order X^(3/4)/(log X log log X) for even values in every fixed index class modulo any power of two. For odd values the certificate covers powers of two through 4096. Smaller moduli 1 and 2 follow by restricting to a subclass modulo four. The proof is for fixed moduli. Nothing here gives a uniform bound as the modulus grows or a positive limiting density.

For even values, the key step compares the dyadic rational density of a Fourier coefficient correction with the proportion 4/9 of pairs with opposite term-count parity. [Mismatch.lean](lean/Mismatch.lean) checks the elementary finite inequality for this comparison. Its two margins are counts x and y out of n. The proof gives at least n/(27·2^b) disagreements when the observed proportions are each within 1/(27·2^b) of 4/9 and z/2^b respectively. The limiting densities, prime estimates and modular identities in the paper have not been formalized.

## Reproduce

Run from the repository root with Python 3.10+ and Lean 4.19.0.

```sh
cd problems/05-partition-parity-dyadic
python3 certificate/seeds.py | diff - certificate/summary.txt
lean lean/Mismatch.lean | diff - logs/mismatch-lean.txt
```

[seeds.txt](certificate/seeds.txt) is a complete list of prime-pair certificates. Each row contains modulus, index class, first prime and second prime. The independent verifier checks both orders of the index congruence, prime support, trial division and the correction bit via a truncated Euler product. To regenerate the file and summary run `python3 certificate/seeds.py --write`. Generation uses a different theta-series expansion. The small primes need not satisfy the size restriction in the asymptotic proof since Chebotarev supplies the primes in the required intervals.

[ALL-POWERS-PLAN.md](ALL-POWERS-PLAN.md) explores how one might remove the finite limit. It is speculative. Before circulating the draft, seek a review of the level-nine Galois input, the lifting from a single pair, and the unrestricted exponent version of Wang's Faber calculation. No priority claim is made.

## Review status

This is an AI-assisted research draft. The proof and priority await independent review. Corrections are welcome: see [CONTRIBUTING.md](../../CONTRIBUTING.md).
