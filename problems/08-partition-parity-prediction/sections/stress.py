"""Independent integer DP, exhaustive small masks, deterministic large stress tests."""
from math import isqrt
from random import Random
from collections import Counter

def partitions(n):
    p = [1]+[0]*(n-1)
    for j in range(1,n):
        for i in range(j,n):
            p[i] += p[i-j]
    return sum((v%2)<<i for i,v in enumerate(p))

def shift(w,ls,n):
    out=0
    for h in ls:
        out ^= w << h
    return out & ((1<<n)-1)

N=4096
P=partitions(N)
G=[i for i in range(N) if isqrt(24*i+1)**2 == 24*i+1]
T=[i for i in range(N) if isqrt(8*i+1)**2 == 8*i+1]
assert shift(P,G,N)==1
rng=Random(15015)
def check(n,H,D):
    F=shift(P,H,n)
    seeds=[i for i in (G if D==2 else T) if i<n]
    E=[D*i for i in G if D*i<n]
    R=shift(F,E,n)
    assert R==shift(sum(1<<i for i in seeds),H,n)
    for x in seeds:
        if not ((R>>x)&1):
            assert any(h<=x and x-h in seeds for h in H[1:])
            continue
        sources=[x-y for y in E if y<=x and (F>>(x-y))&1]
        assert len(sources)%2==1
        for d in sources:
            a=isqrt((24 if D==2 else 8)*x+1)
            b=isqrt(24*((x-d)//D)+1)
            assert (a*a-2*b*b if D==2 else 3*a*a-4*b*b)==24*d-1
            assert d%D==x%D
    if D==2 and n>=640*len(H)**2:
        for u in range(2):
            misses=sum(not ((F>>i)&1) for i in range(u,n,2))
            assert n<160*misses**2

for D in (2,4):
    for w in range(1<<12):
        check(13,[0]+[1+i for i in range(12) if (w>>i)&1],D)
    for _ in range(500):
        n=rng.randrange(16,N+1)
        check(n,[0]+[rng.randrange(1,2*n) for _ in range(rng.randrange(25))],D)
    for h in range(1,N+1):
        check(N,[0,h],D)
    # Each x=d+D*g gives a Pell solution. Check finite overlap independently.
    S=G if D==2 else T
    counts=Counter(x-D*y for x in S for y in G if D*y<=x)
    print('D',D,'masks',4096+500+N,'max fibre below',N,max(counts.values()))
print('All assertions passed')
