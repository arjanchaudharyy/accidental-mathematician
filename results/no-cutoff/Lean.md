# What Lean proves about the cutoff

The main theorem is conditional. In [Bridge.lean](../../Research/Bridge.lean) its type is

```lean
theorem no_cutoff (o : OddSection) (e : EtaHecke) (s : SectionSpace) :
    ¬ ∃ K, Universal.Cutoff p K
```

For any proposed number of checks K, `Ordinary.arbitrarily_late` gives a modulus m ≥ 2, an offset r < m and an index j > K. Every k from 0 to j − 1 passes the divisibility test on p(mk+r). Index j fails. Both theorems take the same three arguments. To obtain an unconditional proof one must supply Lean proofs of all three, or find another argument.

## Inspect it in isolation

With Lean 4.19.0, run these commands from the repository root.

```sh
python3 scripts/standalone.py > NoCutoff.lean
lean NoCutoff.lean
```

This produces a single Std-only file. It includes the original definition of Cutoff, omitting the unrelated large parity computation. Read the printed theorem type alongside the axiom list. Axiom checks detect extra foundational assumptions such as unfinished proofs. Ordinary theorem parameters never appear in that list.

## Three proof obligations

1. **OddSection** connects partition counts in a progression modulo a power of five to the coefficients of η(24z)¹⁹. Compare [Lovejoy and Ono, Corollary 3.2](https://lovejoy.perso.math.cnrs.fr/5powers.pdf), odd case. Lean proves the index change from 24y = 5ᵃs + 1 and the reduction to s ≡ 19 modulo 24.
2. **EtaHecke** gives the coefficient identity at positive multiples s of a prime Q > 120. Compare the same paper, Lemma 2.1 and equation (12). The middle quadratic symbol vanishes since Q divides s. Lean uses the identity at Qx and Q²x, reduces the scalars modulo five and proves the required second scalar is nonzero.
3. **SectionSpace** supplies a finite family of coefficient sequences modulo Qᵇ. Its distinguished sequence agrees with p(y) whenever 24y = Qᵇn + 1. The family must obey the T(25) coefficient rule on positive multiples of five. The [paper proof](No-Cutoff.pdf) uses [Chen, Du, Hou and Sun, Theorem 4.1](https://arxiv.org/pdf/1206.6642) directly. The Lean argument instead asks for the underlying representation.

For the third obligation, the intended paper justification starts with Theorem 3.1 of Chen et al. at m = Q, k = b, r = 1. Use the Hecke invariance discussed in their Section 4 at ℓ = 5. In weight λ + γ/2 the middle symbol vanishes on multiples of five and the last multiplier is 5^(2λ+γ−2). Integral series in the space form a finitely generated lattice since a finite number of coefficient coordinates separate elements of the finite-dimensional space, embedding its integral series into a finite power of ℤ. Reduction modulo Qᵇ thus yields a finite family. This paragraph outlines the external argument and has no corresponding Lean proof yet.

## What is checked

- [Ordinary](../../Research/Ordinary.lean) enumerates weakly decreasing positive parts. Lean proves membership is equivalent to the required sum and ordering, and that the list has no duplicates. The function p counts this list. A separate integer recursion multiplies nineteen copies of each factor (1 − Xʲ) through the degree needed. Lean checks the leading coefficient and small examples.
- [FiniteReturn](../../Research/FiniteReturn.lean) proves a common return time for reversible deterministic trajectories in a finite state space. [HeckeCycle](../../Research/HeckeCycle.lean) uses pairs of consecutive coefficient vectors. Since five is a unit modulo Qᵇ, the recurrence runs backwards. The common return to an initial zero vector gives one odd exponent working simultaneously for all x coprime to five.
- [Bridge](../../Research/Bridge.lean) assembles the hypotheses of [NoCutoff](../../Research/NoCutoff.lean). The latter combines the two divisibility tests, proves the first failure at floor(19Q/120) with b = 239 for the specified primes, and uses arbitrarily large primes.

The separate cube shortcut requires a further scalar identity. The squarefree density argument remains outside this formalization.

## Shorter exponents in v0.6

[ShortReturn](../../Research/ShortReturn.lean) proves a finite arithmetic lemma in Lean without any modular-form hypotheses. For each u modulo five and each nonzero v modulo five, there is a time d from 2 through 6 when every solution of the recurrence f(n+2) = u f(n+1) + v f(n) modulo five has f(d) = 0 if and only if f(0) = 0. A kernel computation checks the table on all 20 coefficient pairs and all 25 initial states. The table is used only after verification.

The proof checks zero status because divisibility only sees zero status. Taking b = 2d − 1 gives b ≤ 11. The theorem `ShortReturn.partition_delay` specializes this to ordinary partitions with the same three hypotheses as before. Inspect its printed type at the end of the standalone file.

The [short paper proof](Short-Proof.pdf) uses the additional eigenvalue evaluation in Lovejoy and Ono, Theorem 2.2. It bounds b by 9. That sharper bound and the full partition theorem remain outside the unconditional Lean results.
