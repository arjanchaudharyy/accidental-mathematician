"""Exact comparison of all affine predictors using the last 16 parity bits.
Uses Python 3.10+, no third-party packages. Not part of the Lean proof.
"""
from pathlib import Path
import re

n=65536
text=(Path(__file__).resolve().parents[3]/'problems/08-partition-parity-prediction/lean/Prediction/FilterExample.lean').read_text()
word=int(re.search(r'def word : Nat := (0x[0-9a-f]+)',text).group(1),16)
p=[int(c) for c in format(word,f'0{n}b')]
if len(p)!=n: raise ValueError('unexpected length')
L=16
size=1<<L
rows=[[0]*size for _ in range(16)]
past=0
for i,x in enumerate(p):
    if i>=L: rows[i%16][past]+=1-2*x
    past=((past<<1)|x)&(size-1)
print('class count min_errors lag_mask constant')
for u,row in enumerate(rows):
    for k in range(L):
        bit=1<<k
        for j in range(0,size,2*bit):
            for a in range(j,j+bit):
                x,y=row[a],row[a+bit]
                row[a],row[a+bit]=x+y,x-y
    mask=max(range(size),key=lambda i:abs(row[i]))
    c=int(row[mask]<0)
    count=(n-L)//16
    best=(count-abs(row[mask]))//2
    def wrong(mask,c):
        return sum(p[i]^c^(sum(p[i-h] for h in range(1,L+1) if mask>>(h-1)&1)%2)
                   for i in range(L+u,n,16))
    if best!=wrong(mask,c) or (count-row[19])//2!=wrong(19,0):
        raise ValueError('transform mismatch')
    print(u,count,best,hex(mask),c)
