# 04 · No universal cutoff for partition progressions

| | |
| --- | --- |
| **Source** | A question from this project's partition search. It follows on from [problem 03](../03-partition-five-term-test/README.md). |
| **Status** | **Proposed proof that no universal finite cutoff exists.** It awaits independent review. An earlier [ten-term lower bound](LOWER-BOUND.md) is superseded by this result. |
| **Lean** | Proves the result from three explicit modular-form hypotheses taken from published theorems. The hypotheses are not proved in Lean. See [LEAN.md](LEAN.md). [EulerBridge](lean/Cutoff/EulerBridge.lean) proves the inverse-product characterization of the partition counter unconditionally. [Repeat](lean/Cutoff/Repeat.lean) proves infinitely many failures on one delayed progression, from the same three hypotheses. [Five](lean/Cutoff/Five.lean) reduces the odd-section hypothesis further. The odd dissection, the eta recurrence and the stable space remain hypotheses. See [FIVE.md](FIVE.md). |
| **Computation** | Convention checks, a parity scan to $1.2\times10^{10}$ and an Euler cross-check |
| **Logs** | [No-cutoff check](logs/no-cutoff-check.txt) · [Lower-bound check](logs/lower-bound-check.txt) · [Parity scan](logs/scan12.txt) · [Euler check](logs/euler.txt) · [Dissection check](logs/dissection.txt) · [Lean log](../../verification/lean-log.txt) · [Five Lean log](logs/five-lean.txt) |
| **Files** | [paper/](paper) short and original proofs · [lean/](lean) library `Cutoff` · [single-file Lean export](NoCutoff-standalone.lean) · [checks/](checks) |

The parity scan and the Euler check are long runs. CI does not repeat them. CI runs `./scripts/five.sh` for the separate Five module. Their commands are in [LOWER-BOUND.md](LOWER-BOUND.md).

[New Lean reduction of the odd section](FIVE.md) · [Finite checks](logs/dissection.txt)

[Short proof](paper/Short-Proof.pdf) · [Short proof source](paper/Short-Proof.tex) · [Original proof](paper/No-Cutoff.pdf) · [LaTeX](paper/No-Cutoff.tex) · [Lean status](LEAN.md) · [Verification log](../../verification/lean-log.txt) · [Single-file Lean export](NoCutoff-standalone.lean)

Let $p(n)$ denote the number of unrestricted partitions. No single finite $K$ works simultaneously for every $m\ge2$ and $0\le r<m$ in the implication

$$
\left[\forall\,0\le k<K,\quad m\mid p(mk+r)\right]
\Longrightarrow
\left[\forall\,k\ge0,\quad m\mid p(mk+r)\right].
$$

This concerns initial terms with the step equal to the modulus. Bounds that depend on the progression are fully compatible with this result. The question arose from the project's search. This is a proposed proof from published theorems. Independent review and historical priority are pending.

## The short proof

The first page uses Theorem 1 of Lovejoy and Ono directly for primes congruent to 4 modulo 5. The second page covers every prime above 120, using b = 9, 7, 7, 3 for prime residues 1, 2, 3, 4 modulo 5 respectively. Both arguments use published theorems. The [Lean proof](LEAN.md) gives b ≤ 11 conditional on three explicitly stated inputs.

## Why the first failure can be delayed in the original proof

Choose a prime $Q>120$. The construction fixes the first failing index at $j=\lfloor19Q/120\rfloor$. It arranges two complementary tests on the same progression.

- The prime power $Q^b$ divides every term by a theorem of Chen, Du, Hou and Sun.
- Divisibility by $5^{a+1}$ depends on a coefficient of $\eta(24z)^{19}$ modulo five. The Lovejoy–Ono recurrence makes the coefficient zero until a multiple of $Q$ is reached. At that point the coefficient is exactly 1 modulo five.

We pick $b=239$ first. For $Q\equiv4\pmod5$ the shorter $b=3$ works. Then the first theorem supplies the odd exponent $a$. Write $19Q=120j+c$, $0<c<120$. With $N=5^aQ^b$, the step is $5N$ and the offset is $(Nc+1)/24$. In particular, the offset is reduced and the step is exactly the modulus. See the PDF for the proof of both tests.

For instance, $Q=1009$ gives 159 passes and failure on term 160. This example uses the existence of the exponent supplied by Theorem 4.1, not a direct evaluation of 160 partition numbers.

For a larger example take the prime $Q=6315839$. Then $Q\equiv4\pmod5$ and $19Q=120\cdot1000007+101$. With $N=5^a Q^3$ and the odd exponent $a$ supplied by Theorem 4.1, the progression with step $5N$ and offset $(101N+1)/24$ passes **1,000,007 tests** before the first failure. The [convention checker](checks/no-cutoff-check.py) verifies primality and the first multiple by direct search. It also checks small instances of the normalization and the coefficient recurrence against independent expansions. See [output](logs/no-cutoff-check.txt). These finite checks do not compute $a$ or evaluate the partition numbers in this large example.

## How often does a prescribed delay occur?

A separate [squarefree extension](Squarefree.md) gives a lower density greater than 98.24% for the set of attainable first-failure indices. It uses a common multiple of the exponents from the published theorem for each prime factor. This extension is a paper argument outside the Lean formalization.

## Audit the mathematics

The reduction uses [Lovejoy and Ono, equations (6), (12) and Corollary 3.2](https://lovejoy.perso.math.cnrs.fr/5powers.pdf) and [Chen, Du, Hou and Sun, Theorem 4.1](https://arxiv.org/pdf/1206.6642). In the second paper the parameters are $m=Q, k=b, r=1, \ell=5, \mu=1$. Their exponent $2L-1$ depends on $Q,b$ and is independent of the progression index.

The generic reduction is conditional on `DelayProof.Inputs p A`. The functions are arbitrary natural-number sequences. [The concrete proof](LEAN.md) derives these four fields from three modular-form hypotheses and a verified leading coefficient. There are no local axioms or unfinished proof terms.

| Field | Connection to ordinary partitions |
| --- | --- |
| `leading` | The leading coefficient at 19 is 1 by (6). |
| `normalize` | Corollary 3.2 for odd $a$, with $24y=5^a s+1$. This equality implies $s\equiv19\pmod{24}$. |
| `transfer` | Equation (12) restricted to multiples of $Q$, with reduced scalars $u,v$ and $v\ne0$. The zero index satisfies the recurrence trivially. |
| `sieve` | Theorem 4.1 provides one odd exponent simultaneously for all positive $x$ coprime to 5. |

For the optional cube variant, `exact_cube` also takes `Transfer A Q 0 1`, which follows by substituting $Q\equiv4\pmod5$ into (12). The main result needs only the general recurrence.

| Lean file | Checked deduction |
| --- | --- |
| [Orbit](lean/Cutoff/Orbit.lean) | Period 120 by finite verification of all 500 invertible recurrence and initial-state combinations |
| [Return](lean/Cutoff/Return.lean) | Odd layer vanishes, even layer recovers the original coefficient |
| [Prime](lean/Cutoff/Prime.lean) | Arbitrarily large primes, with the required residues |
| [Index](lean/Cutoff/Index.lean) | Integral offset in range and the first multiple of $Q$ |
| [Combine](lean/Cutoff/Combine.lean) | Cancellation of units modulo 5 and combination of coprime divisors |
| [NoCutoff](lean/Cutoff/NoCutoff.lean) | Exact first failure, unbounded delays and negation of the original cutoff statement |

From the repository root, use Lean 4.19.0 with Std.

```sh
lake build Cutoff.Bridge
lake env lean problems/04-partition-universal-cutoff/Inspect.lean
```

For full kernel replay run `./scripts/formal.sh`. The numerical search is separate. The proof does not rely on the observed witnesses, any statistical model, or the parity conjectures discussed in the earlier experiments.
