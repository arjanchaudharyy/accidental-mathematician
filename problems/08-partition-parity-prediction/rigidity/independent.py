"""Finite experiments only. Uses unrestricted-part DP, never Euler's recurrence."""
from itertools import combinations

def partition_bits(n):
    a = [1] + [0]*(n-1)
    for part in range(1, n):
        for j in range(part, n):
            a[j] ^= a[j-part]
    return sum(x << i for i, x in enumerate(a))

def product(f, g, mask):
    out = 0
    while f:
        bit = f & -f
        out ^= g << (bit.bit_length()-1)
        f ^= bit
    return out & mask

def inverse(p, n):
    e = 0
    f = 0
    for i in range(n):
        if ((f >> i) & 1) != (i == 0):
            e |= 1 << i
            f ^= p << i
    return e

def verify(limit=128):
    p = partition_bits(limit)
    e = inverse(p, limit)
    pent = [0] + sorted(j*(3*j+sign)//2 for j in range(1,limit)
                        for sign in (-1,1) if j*(3*j+sign)//2 < limit)
    assert e == sum(1 << j for j in pent)
    failures = []
    checked = 0
    for n in range(1,limit+1):
        mask = (1 << n)-1
        target = e & mask
        # A rule is encoded by 1 plus its delays. Since p(0)=1,
        # each possible residual determines exactly one reduced rule.
        # Unflipped residuals include zero and flipped ones exclude it.
        best = [n+1]*3
        ties = [0]*3
        for flip in (0,1):
            base = product(e, mask, mask) if flip else target
            for count in range(3):
                for J in combinations(range(1,n), count-(1-flip)) if count >= 1-flip else ():
                    rule = base
                    for d in J:
                        rule ^= (e << d) & mask
                    assert rule & 1
                    err = product(rule, p, mask) ^ (mask if flip else 0)
                    assert err == (1-flip) + sum(1 << j for j in J)
                    checked += 1
                    w = rule.bit_count()-1
                    for budget in range(count,3):
                        if w < best[budget]:
                            best[budget],ties[budget] = w,1
                        elif w == best[budget]:
                            ties[budget] += 1
        if n >= 19:
            assert (best[1],ties[1]) == (target.bit_count()-1,1)
            if best[2] < best[1] or ties[2] > 1:
                failures.append((n,best[1],best[2],ties[2]))
        if n in (18,19,35,36,70,71,128):
            print(f'n={n}: budget 1,2 minima={best[1:]} minimizer counts={ties[1:]}')
    print('verified residuals',checked)
    print('exceptions at budget two for n >= 19 (n, cost1, cost2, ties2)')
    print(failures)
if __name__ == '__main__':
    verify()

def widths():
    """For each fixed B, first prefix with cost above B-1 certifies H_B."""
    p = partition_bits(1024)
    prev = 0
    for j in range(1,1025):
        mask = (1 << j)-1
        v,h = min((((p ^ (p << d)) & mask).bit_count(), d)
                  for d in range(1,j+1))
        assert prev <= v <= prev+1
        if v > prev and v >= 2:
            print(f'B={v} H={j-1} weight at H+1={v}')
        if v == 16:
            return
        prev = v
    raise RuntimeError("increase partition table")
if __name__ == '__main__':
    widths()
