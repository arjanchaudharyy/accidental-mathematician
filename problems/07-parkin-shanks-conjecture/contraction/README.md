# Testing dyadic contraction

Write S(n) for the number of even partition values minus the number of odd ones among the first n, starting at p(0). Write F(N) for the sum of S(n)² over 1 ≤ n ≤ N. This is the prefix energy from problems/07-parkin-shanks-conjecture/lean/ParkinShanks/ParkinShanks.lean. The separate window statistic in Energy.md uses a different definition.

## Failure of monotonicity

The simplest proposed induction would bound F(2N) by 8F(N), making F(N)/N³ nonincreasing. The [table](energy27.txt) disproves this at N = 4, 16,384, 65,536 and 8,388,608. At the last example the energy rises from 9,381,978,057,932 to 193,035,390,503,132, more than twentyfold. This rules out monotonicity starting at or before that scale. It says nothing decisive about eventual monotonicity.

## A weaker condition equivalent to balance

[HighEnergy.lean](HighEnergy.lean) proves that Parkin–Shanks is equivalent to the following criterion. For every positive integer k, at every sufficiently large dyadic N, at least one inequality must hold.

$$
kF(2N)<(2N)^3 \quad\text{or}\quad F(2N)\le 4F(N).
$$

If a normalized endpoint is at least 1/k, the second alternative forces the previous normalized value to be at least twice as large. Iterating backwards eventually contradicts any fixed starting value. Conversely the desired limit immediately gives the first alternative. This allows increases whenever the endpoint is small.

A concrete sufficient estimate would be $F(2N)\le3F(N)+CN^2$ for some fixed integer C at all sufficiently large dyadic N. If the second alternative above fails, this estimate gives $F(2N)<4CN^2$, forcing the first for large N. Lean proves this implication as `of_forcing`. The [audit](audit.txt) finds C = 5 sufficient throughout the finite data, chosen after observing them. There is no proof of such a bound for all large N. In fact the estimate would imply $F(N)=O(N^2)$ by summing a geometric series, considerably stronger than required.

## Computation

[dyadic.cpp](dyadic.cpp) uses Jacobi's triangular-number identity modulo two. With E the Euler product and P its inverse, $P(q)=E(q)^3P(q^4)$ because $E(q)^4=E(q^4)$ over the binary field. The exponents of $E(q)^3$ with nonzero coefficients are the triangular numbers. The implementation uses this recursion, then verifies the entire computed polynomial by multiplying it by Euler's generalized pentagonal expansion of E and checking that the result is 1 modulo $q^{134217728}$. These checks ran outside Lean. The final signed bias was +1452.

Run from this directory with GCC and Python 3.

```sh
g++ -std=c++17 -O3 -march=native dyadic.cpp -o /tmp/dyadic
/tmp/dyadic 27 | diff - energy27.txt
python3 audit.py | diff - audit.txt
```

Run from the project root with Lean 4.19.0.

```sh
lake build ParkinShanks.ParkinShanks
lake env lean problems/07-parkin-shanks-conjecture/contraction/HighEnergy.lean
```
