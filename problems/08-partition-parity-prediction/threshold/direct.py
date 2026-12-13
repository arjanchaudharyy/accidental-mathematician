"""Enumerate every fixed XOR rule with both bits at lengths 18 through 23.
Gray code changes one lag per step. Complementing the bit replaces w by n-w.
"""
from functools import lru_cache
@lru_cache(None)
def p(n,k):
    if n==0:return 1
    if k==0:return 0
    return p(n,k-1)+(p(n-k,k) if k<=n else 0)
for n in range(18,24):
    bits=sum((p(j,j)%2)<<j for j in range(n))
    y=bits
    low=n
    winners=[]
    for t in range(1<<(n-1)):
        if t:y ^= bits << ((t&-t).bit_length())
        w=(y&((1<<n)-1)).bit_count()
        if 1<w<n-1:continue
        code=t^(t>>1)
        k=code.bit_count()
        if k<low:low=k;winners=[]
        if k==low:winners.append((int(w>=n-1),[i+1 for i in range(n-1) if (code>>i)&1]))
    print(n,2**n,low,winners)
    expected = [(0,[1,2,5,7,12,15]+([22] if n==23 else []))]
    if n==18:
        expected.append((1,[8,10,11,14,15,16]))
    assert sorted(winners)==expected
