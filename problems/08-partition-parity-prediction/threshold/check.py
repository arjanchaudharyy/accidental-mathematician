"""Exhaust every output with <= one mistake via a triangular GF(2) inverse."""
from math import isqrt
N = 512
p = [1] + [0]*(N-1)
for j in range(1, N):
    for i in range(j, N):
        p[i] += p[i-j]
P = sum((x%2)<<i for i,x in enumerate(p))
# Compute the unique inverse by removing successive residual bits.
E, residual = 0, 1
for i in range(N):
    if residual >> i & 1:
        E ^= 1 << i
        residual ^= P << i
assert residual % (1<<N) == 0
assert E == sum(1<<j for j in range(N) if isqrt(24*j+1)**2 == 24*j+1)
total = 0
last = None
for n in range(1, N+1):
    mask = (1<<n)-1
    zero = E & mask  # constant zero forces the sole error at zero
    perfect = 0
    for i in range(n):
        perfect ^= E << i
    perfect &= mask
    # Complemented rule, with either no error or exactly one at i>0.
    flips = [perfect]+[(perfect ^ (E << i)) & mask for i in range(1,n)]
    best = min(x.bit_count() for x in flips)
    total += n+1
    if best <= zero.bit_count():
        last = n
    if n >= 19:
        assert best > zero.bit_count()
    if n in (22,35,100,512):
        print(n, "terms, minimum delays for zero / flipped bit:", zero.bit_count()-1, best-1)
print(total, "candidate masks across lengths 1..512")
print("Last prefix where a flipped rule ties or wins in this test:",last)
assert last == 18 and total == 131840
