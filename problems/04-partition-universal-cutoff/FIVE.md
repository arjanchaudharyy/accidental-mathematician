# What remains of the odd section

[Lean](lean/Cutoff/Five.lean) · [Kernel replay](logs/five-lean.txt) · [Source](https://lovejoy.perso.math.cnrs.fr/5powers.pdf), Theorem 3.1 and the proof of Corollary 3.2.

For positive odd $a$ put $c=5^a 3^{a-1}$, $r=(19\cdot5^a+1)/24$ and $S_a(q)=\sum_{i\ge0}p(5^a i+r)q^i$. Put $E_b(q)=\prod_{1\le j\le b}(1-q^j)$. The remaining input called `Ordinary.Five.Dissection` asks for

$$
E_b(q)^6 S_a(q) \equiv c E_b(q^5)^5
\pmod{5^{a+1},q^{b+1}}
$$

for every $b$. This is the odd case of the leading dissection in the cited paper, after clearing the denominator. The statement uses no division of residues by 5. We have not proved this input in Lean.

## Checked steps

1. `eta19` rewrites the coefficient at $24n+19$ as the degree-$n$ coefficient of $E_n(q^5)^4 P(q)$ modulo 5, where $P$ is the ordinary partition series. This uses the verified Euler inverse and $(1-X)^5\equiv1-X^5$. The theorem `odd_iff` gives the corresponding equivalent statement with only partition data.
2. `cleared` verifies $E_b(q)^6 E_b(q)^{19}\equiv E_b(q^5)^5$ modulo 5 at **every** coefficient. Multiplication by $c$ lifts this equality to modulus $5^{a+1}$.
3. `extract` compares $S_a$ with $c E_b^{19}$ under the dissection assumption. At degree $n$, lower coefficients cancel by strong induction and the diagonal multiplier is 1. This works over the composite residue ring.
4. `odd_of_dissection` takes $b=n$ and converts signed coefficients back to the project's natural residues. `no_cutoff_of_dissection` composes with the existing bridge. Its three explicit hypotheses are **Dissection, EtaHecke and SectionSpace**.

The new module is replayed separately against the checked main project. From the root run

```sh
./scripts/formal.sh
./scripts/five.sh
python3 problems/04-partition-universal-cutoff/checks/dissection.py | diff -u problems/04-partition-universal-cutoff/logs/dissection.txt -
```

The last command compares finite products against the pentagonal recurrence. It tests 787 coefficients over four exponents. These data are outside the Lean proof.

## Next mathematical target

Establish the exact base identity $E(q)^6 S_1(q)=5 E(q^5)^5$ (Ramanujan's 5-dissection). Higher odd exponents require a lifting argument. A direct iteration of the leading congruence loses two powers of 5 when advancing from $a$ to $a+2$. The next section is obtained by selecting indices $25i+19$ since $r_{a+2}-r_a=19\cdot 5^a$. A proof needs control of the discarded terms after this selection.
