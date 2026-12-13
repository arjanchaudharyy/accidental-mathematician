# 02 · Distinct prime factors inside a prime gap

| | |
| --- | --- |
| **Source** | [MathOverflow question 376217](https://mathoverflow.net/questions/376217/) |
| **Status** | **Disproved.** Two explicit counterexamples to the proposed bound. The analytic claims in the draft are unreviewed. |
| **Lean** | None |
| **Computation** | Exact integer checks: a sieve for the indices and trial division for the factors |
| **Logs** | [Counterexample check](logs/counterexamples.txt) |
| **Files** | [paper/](paper) draft and Typst source · [checks/](checks) checker |

[Original MathOverflow question](https://mathoverflow.net/questions/376217/) · [Research draft](paper/Prime-Gaps.pdf) · [Exact finite checks](checks/Verify-Gaps.py)

The 227th and 228th primes are 1433 and 1439. The nine distinct prime factors of the five interior integers sum to 1854. Their mean is 206, exceeding $454/\sqrt{\log 227}$. A second example at index 143688 exceeds the proposed bound by more than a factor of three.

Run `python3 problems/02-prime-gap-factor-bound/checks/Verify-Gaps.py` from the root. A sieve verifies the indices, trial division verifies factors, and integer inequalities avoid relying on rounded logarithms.

The attached AI-generated draft also discusses unbounded violations, an asymptotic sum, and a proposed equivalent criterion for the Riemann hypothesis. Those arguments await independent review. Only the two finite examples are checked by this script. The Riemann hypothesis remains unresolved by this work.
