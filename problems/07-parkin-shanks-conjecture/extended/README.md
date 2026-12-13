# Extending the scale test to 1,073,741,824 terms

The program computes the parity of every ordinary partition number at indices 0 through 1,073,741,823, including the empty partition. It checks each new block using two coefficient identities. The resulting bounds concern only the tested dyadic endpoints. They do not prove an asymptotic estimate or a density.

Let $E(q)=\prod_{m\ge1}(1-q^m)$ and $P(q)=E(q)^{-1}$. Work over the two-element field. The identities $E(q)^2=E(q^2)$ and $E(q)^4=E(q^4)$ give

$$
P(q)=E(q)P(q^2)=E(q)^3P(q^4).
$$

Euler's pentagonal theorem gives the support of $E(q)$ at 0 and $k(3k\pm1)/2$ for $k\ge1$. Jacobi's identity gives the support of $E(q)^3$ at $k(k+1)/2$ for $k\ge0$. In either expansion, a shift $g$ acts only on the output section indexed by $g\bmod B$, where $B=2$ or $4$. Within that section it shifts by $\lfloor g/B\rfloor$. This avoids explicitly inserting zeros into the smaller parity table. The implementation processes each section in disjoint cache-sized tiles. It compares both expansions at every power of two, starting from $p(0)=1$. They share the bit-shift engine, so these are independent identities with a common implementation. A separate prior program checked the inverse product through $2^{27}$ coefficients.

Write $S(N)$ for the number of even values minus the number of odd values in the first $N$ indices, and $F(N)=\sum_{t=1}^N S(t)^2$. The text table has one line per endpoint. A yes in the line for $2N$ means $F(2N)>8F(N)$. The audit computes the maximum of $(F(2N)-cF(N))/N^2$ using exact rational arithmetic. The growth ratios in the three-row summary are rounded. No floating-point comparison is used for the inequalities.

## Reproduce

Run in this directory with GCC, OpenMP and Python 3.

```sh
g++ -std=c++17 -O3 -march=native -fopenmp tiled.cpp -o /tmp/partition-tiled
OMP_NUM_THREADS=5 /tmp/partition-tiled 30 > /tmp/partition-energy30.txt
diff -u energy30.txt /tmp/partition-energy30.txt
python3 verify.py | diff -u audit.txt -
```

The earlier data are in [energy27.txt](../contraction/energy27.txt). This is an exact finite computation outside Lean.

At N = 536,870,912 the excess divided by N² is 52070392943888251/9007199254740992. This is the first dyadic violation for C = 4 and C = 5. It does not refute the eventual inequality. Earlier endpoints alone would have suggested a maximum of 7/2.
