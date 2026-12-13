"""Search twice an odd Ramanujan modulus. Only the parity obstruction is tested."""
import argparse
from math import isqrt

# Insert a zero bit between consecutive bits of one byte.
SPREAD = [
    sum(((b >> i) & 1) << (2*i) for i in range(8)).to_bytes(2, 'little')
    for b in range(256)
]


def parity(n):
    """Bit i of the result is p(i) mod 2 through i = n."""
    if not n:
        return 1
    # In characteristic two, P(q) = E(q) P(q^2).
    half = parity(n // 2).to_bytes(n // 16 + 1, 'little')
    a = int.from_bytes(b''.join(SPREAD[b] for b in half), 'little')
    b = a
    for j in range(1, isqrt(2*n//3) + 2):
        g = j*(3*j-1)//2
        if g > n:
            break
        b ^= (a ^ (a << j)) << g
    return b & ((1 << (n+1)) - 1)


def odd_steps(limit):
    """Enumerate a sufficient family, with no completeness assumption."""
    for a in range(limit.bit_length()):
        if 5**a > limit:
            break
        for b in range(limit.bit_length()):
            v = 5**a * 11**b
            if v > limit:
                break
            for d in (1, 7, 49):
                u = v*d
                if u > limit or u == 1:
                    continue
                r = pow(24, -1, u)
                # Vary the last 5-adic digit and the last 7-adic digit separately.
                shifted = a >= 3 and a % 2 == 1
                for j in range(5 if shifted else 1):
                    for t in range(7 if d == 49 else 1):
                        x = (r + j*(u//5) + t*(u//7)) % u
                        if d == 49 and x % 49 not in (19, 33, 40, 47):
                            continue
                        if shifted and (x-r) % (5**a) not in (0, 5**(a-1), 4*5**(a-1)):
                            continue
                        yield u, x


def search(n):
    p = parity(n).to_bytes(n//8 + 1, 'little')
    results = []
    for u, x in odd_steps(n//10):
        for r in (x, x+u):
            for k in range((n-r)//(2*u) + 1):
                i = 2*u*k + r
                if p[i//8] >> (i % 8) & 1:
                    results.append((k, 2*u, r, i))
                    break
    return sorted(results, reverse=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('limit', type=int, nargs='?', default=14318288)
    n = parser.parse_args().limit
    if n < 10:
        parser.error('limit must be at least 10')
    print('first failing k, modulus, residue, index')
    for row in search(n)[:20]:
        print(*row)
