# 06 · Partition parity in the eight classes modulo 8

| | |
| --- | --- |
| **Source** | Localizes the global lower bound of L. Wang ([arXiv 2611.10899](https://arxiv.org/abs/2611.10899)) for even and odd values of $p(n)$ to each index class modulo 8 |
| **Status** | **Proposed theorem.** The asymptotic argument, priority and independent review are outstanding. [Problem 05](../05-partition-parity-dyadic/README.md) proposes a later extension to all powers of two. |
| **Lean** | [ParityEight.lean](lean/ParityEight.lean) and [ParityFour.lean](lean/ParityFour.lean) check the local residue arithmetic. They need only Std. The analytic argument is not formalized. |
| **Computation** | [check.py](checks/check.py) tests the proposed identity on 9,462 prime pairs with exact parity bits |
| **Logs** | [Finite tests](logs/test.txt) · [Lean, mod 8](logs/lean-eight.txt) · [Lean, mod 4](logs/lean-four.txt). CI regenerates all three. |
| **Files** | [paper/](paper) review draft and LaTeX source · [lean/](lean) · [checks/](checks) |

Wang obtains a global lower bound on the counts of even and odd values of p(n). This draft proposes the same order of lower bound within each index class modulo eight. It does not settle Parkin–Shanks. Priority and independent review are outstanding.

Run these commands from this folder with Lean 4.19.0 and Python 3.

```sh
lean lean/ParityEight.lean | diff - logs/lean-eight.txt
lean lean/ParityFour.lean | diff - logs/lean-four.txt
python3 checks/check.py | diff - logs/test.txt
```

The first file checks the choice of prime residue, localization of each summand and the implication from an even number of terms with odd sum. The second checks the preliminary modulo-four argument. They are separate from the main project's replay. The finite test uses Euler's pentagonal series to compute exact parity bits and independently forms the eta coefficient from squares. It checks the proposed identity for 9,462 pairs, including pairs with a nonzero exceptional term when present. Finite tests cannot establish an asymptotic estimate.

## Questions for reviewers

1. Does the adaptation of Wang's principal-part calculation at exponent 32 leave exactly the indicated term?
2. Can one find a prior localization result that includes this bound? Check preprints citing Wang as well as work on Subbarao's conjecture.
3. Can the argument extend to 16 classes? At exponent 64 several Faber terms can survive. A density result for the required joint coefficient patterns would need proof.

## Suggested review request

Subject: A possible modulo-eight refinement of your partition parity bound

Dear Professor Wang,

I’m Arjan Chaudhary. In an AI-assisted project I’ve been exploring whether your lower bound for partition parity can be localized. The attached draft tries exponent 32 with primes in classes 13 and 19 modulo 24. It uses a lift modulo 192 to place both sums in one index class modulo eight.

Would you be willing to flag any issue with the adaptation of Proposition 3.1 or point me to earlier work on this refinement? The elementary residue calculations are checked in Lean. The analytic proof is a draft.

Thank you for your time,
Arjan

## Source audit, 13 December 2026

[Wang, Lemma 2.3 and (2.24)](https://arxiv.org/pdf/2611.10899) requires a positive second argument coprime to the first prime and product 23 modulo 24. For the 32-shift and residues 13 and 19 the products are 13(19−8) and 19(13−8), both 23 modulo 24. A positive quotient by the first prime would be less than 2 and congruent to 23 modulo 24. This checks both applications. Wang's displayed (3.8) concerns 4 and 16. The 32 case still requires the draft's own cancellation argument.

[Charlton, Mauth and Medvedovsky, Proposition 6.1 and Corollary 6.3](https://arxiv.org/pdf/2411.17638) give the two distinct prime inputs. The form at 13 is exactly C¹³. The distinguished form at 19 is a sum, so the prime assertion for C¹⁹ uses the positive density corollary, with support forcing the prime class. It does not require all primes in that class. This audit checks those inputs only.
