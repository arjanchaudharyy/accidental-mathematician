"""Check the mod-eight prime-pair identity. Uses only Python's standard library."""
from math import gcd, isqrt
from itertools import product

def primes(y):
    return [p for p in range(y,2*y+1) if all(p%i for i in range(2,isqrt(p)+1))]

def units(n):
    return [u for u in range(1,isqrt(n)+1) if gcd(u,6)==1]

def eta(k,n):
    v=1
    for j in range(k.bit_length()):
        if k>>j & 1:
            w=0
            for u in units(n>>j):
                w ^= v << (u*u << j)
            v=w & ((1<<(n+1))-1)
    return v

def partitions(n):
    # Euler pentagonal series E. Over F2, P(x)=E(x)*P(x^2).
    v=1
    for j in reversed(range(n.bit_length())):
        w=v
        for k in range(1,isqrt(n>>j)+2):
            for t in [k*(3*k-1)//2,k*(3*k+1)//2]:
                if t<<j <= n: w ^= v << (t<<j)
        v=w & ((1<<(n+1))-1)
    return v.to_bytes(n//8+1,'little')

def check(y):
    pr=primes(y)
    ds=[d for d in pr if d%24==13]
    ss=[s for s in pr if s%24==19]
    p=partitions((4*y*y+1)//24)
    assert p[0]==sum((v%2)<<i for i,v in enumerate([1,1,2,3,5,7,11,15]))
    c=eta(19,2*y)
    squares={32*u*u for u in units(4*y//32)}
    counts=[0]*8
    for d,s in product(ds,ss):
        args=[(a*(b-t)+1)//24 for a,b in [(d,s),(s,d)] for t in squares if t<b]
        bits=[(p[n//8]>>(n%8))&1 for n in args]
        r=((d*(s-32)+1)//24)%8
        assert all(n%8==r for n in args)
        assert sum(bits)%2 == ((c>>s)&1) ^ int(d+s in squares)
        if (c>>s)&1 and d+s not in squares and len(args)%2==0:
            assert set(bits)=={0,1}
            counts[r]+=1
    print('Y',y,'pairs',len(ss)*len(ds),'qualifying by index class',counts)
    return counts

if __name__=='__main__':
    assert __debug__
    for y in (300,1200,3000,6000):
        counts=check(y)
    assert min(counts)>0
