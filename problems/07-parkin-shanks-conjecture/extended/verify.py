"""Compare extended dyadic checkpoints with the earlier Euler inverse computation."""
from fractions import Fraction
from pathlib import Path

root = Path(__file__).resolve().parent
data = (root/'energy30.txt').read_text().splitlines()
base = (root.parent/'contraction'/'energy27.txt').read_text().splitlines()[1:]
if not data[:len(base)] == base:
    raise ValueError("Disagreement with the earlier inverse computation")
if len(data) != 32:
    raise ValueError("Expected a header and 31 dyadic endpoints")
print("Every signed bias and prefix energy through 2^27 matches the v0.9 run.")
entries = []
for j, line in enumerate(data[1:]):
    n, s, f, flag = line.split()
    n, s, f = int(n), int(s), int(f)
    if n!=1<<j or (n-s)%2 or abs(s)>n or abs(s)**3>3*f:
        raise ValueError(line)
    if j:
        prev = entries[-1][2]
        if f<prev or (f>8*prev)!=(flag=='yes'):
            raise ValueError(line)
    entries.append((n,s,f))
print("N even odd F(N) F(N)/F(N/2) (F(N)-4F(N/2))/(N/2)^2")
for i in [-3,-2,-1]:
    n,s,f=entries[i]
    prev=entries[i-1][2]
    print(n,(n+s)//2,(n-s)//2,f, f"{f/prev:.10f}", Fraction(f-4*prev,(n//2)**2))
for c in (3,4,7,8):
    val,x=max((Fraction(g-c*f,n**2),n)
              for (n,_,f),(_,_,g) in zip(entries, entries[1:]))
    print(f"c={c}, maximum (F(2N)-cF(N))/N² = {val} at N={x}")
print("N where normalized energy increases:",[int(row.split()[0])//2
                                               for row in data[1:] if row.endswith(' yes')])
