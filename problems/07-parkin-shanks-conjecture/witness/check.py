"""Cross-check dyadic endpoints against the earlier two-identity implementation."""
from pathlib import Path
from fractions import Fraction
import sys
here=Path(__file__).resolve().parent
data=(here.parent/'extended'/'energy30.txt').read_text().splitlines()[1:]
seen={}
for line in Path(sys.argv[1]).read_text().splitlines():
    tag,*fields=line.split()
    vals=list(map(int, fields))
    if tag=='D':
        n,x,a,y,b=vals
        if n!=1 and seen.get(n)!=(x,a):
            raise ValueError(line)
        seen[n]=(x,a)
        seen[2*n]=(y,b)
    if tag=='MAX':
        n,d,z=vals
        if z!=n*n or not 5*z<d<6*z:
            raise ValueError(line)
        print("maximum over all N",Fraction(d,z),"at",n)
if set(seen)!={1<<k for k in range(32)}:
    raise ValueError("missing endpoint")
for row in data:
    n,s,f,_=row.split()
    if seen[int(n)]!=(int(s),int(f)):
        raise ValueError(row)
print("all 31 earlier dyadic checkpoints match")
print("dyadic maximum",max((Fraction(seen[2*n][1]-4*f,n*n),n)
      for n,(_,f) in seen.items() if 2*n in seen))
