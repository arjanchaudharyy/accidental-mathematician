"""Exact finite inequalities. The C++ experiment supplies the energy values."""
from fractions import Fraction
from pathlib import Path

lines = Path(__file__).with_name("energy27.txt").read_text().splitlines()
samples = []
for j, row in enumerate(lines[2:]):
    a,b,c,d = row.split()
    n,s,f = map(int, (a,b,c))
    if n != 2**j or abs(s)**3 > 3*f:
        raise ValueError(row)
    if j:
        t,g = samples[-1]
        if (f>8*g) != (d=="yes"):
            raise ValueError(row)
    samples.append((n,f))
if len(samples) != 28:
    raise ValueError("Expected every power through 2^27")
steps = [(n,f,g) for (n,f),(_,g) in zip(samples,samples[1:])]
print("N with F(2N)>8F(N):", [n for n,f,g in steps if g>8*f])
for c in (3,4,7,8):
    ratio,n = max((Fraction(g-c*f,n*n),n) for n,f,g in steps)
    print(f"c={c}, maximum (F(2N)-cF(N))/N² = {ratio} at N={n}")
