# Source audit and independent checks

13 December 2026. This is a targeted literature review, not a certificate of priority. The five-page draft contains a proposed proof. The reviewers in this pass were two separate AI agents. No human reviewer has endorsed it and no material was sent externally.

## What was searched

The search covered ordinary partition parity, changes between consecutive values, p(n−1) and delayed values, linear combinations and recurrences modulo two, automaticity, short binary words, lower bounds in arithmetic progressions, eta powers, nilpotence and the formalization of partition parity. We used web and arXiv searches and checked primary arguments at the locations below. Results about partitions restricted by number or size of parts, or the parity of the number of parts of a partition, address different sequences. Search terms in English and French do not exhaust the literature. In particular there has been no exhaustive MathSciNet or zbMATH citation audit.

## Sources in paper order

1. J.-L. Nicolas and A. Sárközy, [On the parity of partition functions](https://doi.org/10.1215/ijm/1255986266), Illinois J. Math. 39 (1995), §2, Theorem 1 and Corollary 1. Their G counts adjacency changes for the ordinary partition function. Their logarithmic lower bound is an antecedent, not a claim about the current best result. In our notation this example uses H = {0,1}, up to the boundary at zero.
2. S. Wolfe, [Parity of the partition function and the modular discriminant](https://msp.org/involve/2008/1-1/involve-v1-n1-p02-s.pdf), Involve 1 (2008), Theorem 1.1. The discriminant identity is known. The proof uses the squarefree nonzero input separately from the necessary support condition. In particular it never assumes every prime times a square has odd coefficient. For example 125 has two positive odd representations by x²+4y², (11,1) and (5,5).
3. J.-L. Nicolas and J.-P. Serre, [Formes modulaires modulo 2, l'ordre de nilpotence des opérateurs de Hecke](https://arxiv.org/pdf/1204.1036), §4 and Theorem 5.1. Binary digits of 1+4+⋯+4^(t−1) give code [0,2^(t−1)−1]. Equations (16) and (17) are the witness and nilpotence assertions.
4. Nicolas and Serre, [Structure de l'algèbre de Hecke](https://arxiv.org/pdf/1204.1039), §7, (6) and (9). The degree-one part of each operator at a prime 5 modulo 8 is T₅. Distinct primes are required to identify the squarefree coefficient by taking the first coefficient after applying the operators.
5. J. Bellaïche and J.-L. Nicolas, [Parité des coefficients de formes modulaires](https://people.brandeis.edu/~jbellaic/preprint/ParitecoefV6.pdf), author version V6. Proposition 12 controls primes of odd valuation. Proposition 13 includes the squarefree nonvanishing input. Section 6 uses these same exponents and (6.3)–(6.6) supply a uniform support bound for the growing exponent used in the even estimate. The support results and this choice of exponent are prior work.
6. K. Ford, [large sieve notes](https://ford126.web.illinois.edu/sieve_notes_large_sieve.pdf#page=7), Theorem 6.5. Apply the bound with the displayed local exclusions. Primes dividing M are exempt from the second root, since the second expression is M times a prime. The product estimate in the draft keeps the dependence on the shift explicit. Standard auxiliary inputs are Mertens' estimates, the totient bound h/φ(h) ≪ log log(3h) and the prime number theorem in fixed reduced progressions.
7. [NIST DLMF §27.14](https://dlmf.nist.gov/27.14), Euler's reciprocal product and pentagonal expansion. The relation 24g+1 = z² for pentagonal g produces the square term in (3). The separate certificate generator uses Jacobi's triangular identity, but its correctness is not trusted by Lean.
8. J. Bellaïche, B. Green and K. Soundararajan, [Nonzero coefficients of half-integral weight modular forms mod ℓ](https://arxiv.org/pdf/1704.07440), Theorem 2 and §4. The theorem counts primes with a fixed multiplier, not arbitrary varying multipliers. Here 3M is fixed before X grows. A is a subset of the required positive interval once d=0 is excluded. Section 4 discusses limitations of the method.

## Other comparisons

- Berndt, Yee and Zaharescu, [On the parity of partition functions](https://www.mi.uni-koeln.de/NumberTheory/teaching/Seminare/Partitionen/pages/vortragS08.pdf), §3, already use Euler products, cancellation and coverage to bound parity counts. The dense complement on page 4 adapts a familiar idea. The isolated shift is the key extra step.
- L. Wang, [New lower bounds for even and odd values of the partition function](https://arxiv.org/abs/2611.10899), Theorem 1.1, is a much stronger global exponent for the ordinary unfiltered sequence. Our proposed contribution concerns growing sets of delayed terms and prescribed dyadic classes. It should not be described as an improvement to that global exponent.
- [Automatic sequences and parity of partition functions](https://doi.org/10.1016/j.aam.2025.102869) concerns automaticity. Qualitative nonautomaticity by itself does not give the lower bounds in this note.
- [Formal Conjectures, PartitionParity](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Paper/PartitionParity/) is related Lean work. This project does not claim the first formal treatment of partition parity. Its certificate uses only Std, descending lists and a packed finite inverse product.

## What is proposed here

The claim to investigate for priority is the combination of uniform control of translated discriminant coefficients, localization in every fixed power-of-two class, and a growing family of arbitrary binary affine predictors. The earlier project proof in [Filters.md](../../07-parkin-shanks-conjecture/notes/Filters.md) used a separate congruence condition per shift, with constants depending on that set. A prime number theorem for a fixed progression would not justify growing that set. The current draft uses one fixed progression and a uniform upper sieve for the unwanted shifts.

## Critical review notes

Two model reviews started with the earlier fixed-mask argument. One derived the extension using discriminant powers and the squarefree multiplier. The other checked the proposed extension separately against the Hecke inputs and the sieve ranges, identified the published support propositions, and suggested the even estimate. Both were involved in developing the final argument. Their feedback is not external peer review.

- The lag zero is compulsory. Without it one can shift all data beyond the sample.
- A fixed exponent is used for the odd bound. The constants can grow fast in D. The growing exponent appears only in the even bound and relies on a uniform counting estimate.
- For large square factors count possible translated integers directly. For small factors the prime variable is large enough to survive the exclusion of small primes. Nonempty ranges have V ≥ Q². No prime distribution result with modulus depending on a lag is assumed.
- Theorem 1 permits the choice of rule after observing X data points. It does not give a simultaneous lower bound on the errors of adaptive rules which change with n.
- Independent human review is still needed on (2), on the normalization of (3), and on whether a stronger result is already implicit in later work on parity changes. The analytic argument has not been verified in a theorem prover.
