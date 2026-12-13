"""Audit the alternating-input obstruction with exact integer series."""
from fractions import Fraction
from math import isqrt

def cycle():
    mask = 1
    total = 0
    print("m   minus mod4  plus mod4   first   second  weighted")
    for m in range(1,9):
        x = m*(3*m-1)//2
        y = x+m
        mask ^= 1 << (x%4)
        first = mask.bit_count()
        mask ^= 1 << (y%4)
        second = mask.bit_count()
        total += first+2*second
        print(f"{m:1} {x%4:8} {y%4:10} {first:9} {second:8} {first+2*second:8}")
    assert mask==1 and total==44
    print("Limiting density from cycle", Fraction(total,4*3*8))

def counts(n):
    def gaps():
        yield 0
        for k in range(1,isqrt(n)+1):
            yield k*(3*k-1)//2
            yield k*(3*k+1)//2
    bits = 0
    q = ((1 << n) - 1)//15
    for g in gaps():
        if g<n: bits ^= q<<g
    return (bits & ((1 << n)-1)).bit_count()

if __name__=='__main__':
    cycle()
    print("N   ones    density")
    for i in range(8,21,2):
        n=1<<i
        w=counts(n)
        print(n,w,w/n)
