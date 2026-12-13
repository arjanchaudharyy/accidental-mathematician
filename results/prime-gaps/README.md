# Distinct prime factors inside a prime gap

[Original MathOverflow question](https://mathoverflow.net/questions/376217/) · [Research draft](Prime-Gaps.pdf) · [Exact finite checks](Verify-Gaps.py)

The 227th and 228th primes are 1433 and 1439. The nine distinct prime factors of the five interior integers sum to 1854. Their mean is 206, exceeding $454/\sqrt{\log 227}$. A second example at index 143688 exceeds the proposed bound by more than a factor of three.

Run `python3 results/prime-gaps/Verify-Gaps.py` from the root. A sieve verifies the indices, trial division verifies factors, and integer inequalities avoid relying on rounded logarithms.

The attached AI-generated draft also discusses unbounded violations, an asymptotic sum, and a proposed equivalent criterion for the Riemann hypothesis. Those arguments await independent review. Only the two finite examples are checked by this script. The Riemann hypothesis remains unresolved by this work.
