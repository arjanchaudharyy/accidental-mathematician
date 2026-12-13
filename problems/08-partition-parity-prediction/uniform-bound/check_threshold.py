"""Independent finite test of the pentagonal counterexample, Python 3.10+."""
from itertools import combinations
from math import isqrt
N = 4096
p = [1] + [0]*(N-1)
for part in range(1, N):
    for n in range(part, N):
        p[n] += p[n-part]
bits = sum((v % 2) << i for i,v in enumerate(p))
G = [i for i in range(N) if isqrt(24*i+1)**2 == 24*i+1]
out = 0
for g in G:
    out ^= bits << g
assert out % (1 << N) == 1
print(N, "terms,", len(G)-1, "positive delays, only error at 0")
# Exhaustive check of the paper coverage inequality for short masks.
count = 0
for n in range(2,17):
    cap = (1 << n)-1
    tau = max(sum(1 for k in range(1,24*d+1) if (24*d)%k == 0)
              for d in range(1,n))
    ng = sum(g<n for g in G)
    for size in range(n):
        for js in combinations(range(1,n), size):
            f = bits
            for j in js:
                f ^= bits << j
            assert ng <= size+1+((f & cap).bit_count()-1)*tau
            count += 1
print(count, "masks checked over lengths 2 through 16")
