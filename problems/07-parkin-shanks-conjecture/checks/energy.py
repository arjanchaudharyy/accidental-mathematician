"""Exact finite checks for Energy.md. Uses the Python standard library."""
from decimal import Decimal, localcontext
from itertools import accumulate
from math import isqrt


def parity_bits(n):
    """Return the first n partition parities, bit i corresponding to p(i)."""
    # For E = product(1 - q^k), the inverse satisfies P(q) = E(q)P(q^2)
    # over F_2. Multiply the dilated pentagonal series, truncating above n-1.
    mask = (1 << n) - 1
    product = 1
    for j in reversed(range((n - 1).bit_length())):
        out = product
        for k in range(1, isqrt((n - 1) >> j) + 1):
            for t in (k * (3*k - 1) // 2, k * (3*k + 1) // 2):
                if t << j < n:
                    out ^= product << (t << j)
        product = out & mask
    return product


def counts(n, omit=None):
    """Ordinary integer partition counts by unbounded knapsack, optionally omitting one part."""
    a = [1] + [0] * (n - 1)
    for part in range(1, n):
        if part != omit:
            for k in range(part, n):
                a[k] += a[k - part]
    return a


def prefix(bits, n):
    packed = bits.to_bytes((n + 7) // 8, 'little')
    signs = (1 - 2 * ((packed[i // 8] >> (i % 8)) & 1) for i in range(n))
    return list(accumulate(signs, initial=0))


def energy(s, n):
    """All n + H - 1 zero-padded windows, via the prefix sums s."""
    h = n // 2
    assert 2 <= n < len(s) and n == 2*h
    return (sum(s[t]**2 for t in range(1, h))
            + sum((s[t] - s[t-h])**2 for t in range(h, n+1))
            + sum((s[n] - s[t])**2 for t in range(n-h+1, n)))


def weighted_disagreements(bits, n):
    """Independent summation over lags. Truncate the shared bit string to n."""
    h = n // 2
    x = bits & ((1 << n) - 1)
    return sum((h-j) * ((x ^ (x << j)) & ((1 << n) - (1 << j))).bit_count()
               for j in range(1, h))


def test_window(s, n):
    h = n // 2
    e = energy(s, n)
    m = max(map(abs, s[:h+1]))
    assert m**3 <= 8*e
    numerator = n*h*h - (h**3 - h)//3 - e
    assert numerator >= 0 and numerator % 4 == 0
    return e, numerator // 4


def check(bits, s):
    # Avoid all q-series identities for this comparison.
    a = counts(4096)
    assert bits % (1 << len(a)) == sum((v & 1) << i for i,v in enumerate(a))
    print('Independent integer partition counts agree for 0 <= n < 4096.')
    n = 128
    omit = [counts(n, j) for j in range(n//2)]
    for j in range(1, n//2):
        assert all(omit[j][i] == a[i] - a[i-j] for i in range(j, n))
    for size in range(2, n+1, 2):
        h = size // 2
        total = sum((h-j) * sum(x & 1 for x in omit[j][j:size]) for j in range(1, h))
        assert total == test_window(s, size)[1]
    print('Direct omitted-part counts agree for every even N from 2 through 128.')
    for size in range(2, 13, 2):
        for x in range(1 << size):
            assert test_window(prefix(x, size), size)[1] == weighted_disagreements(x, size)
    print('Window identity and prefix bound pass on all sign strings of even length 2 through 12.')
    for size in (1024, 2048, 4096):
        assert test_window(s, size)[1] == weighted_disagreements(bits, size)
    print('Direct disagreement sums agree at N = 1024, 2048 and 4096.')


def main():
    if not __debug__:
        raise RuntimeError('Run without -O so all checks execute.')
    nmax = 1 << 20
    bits = parity_bits(nmax)
    s = prefix(bits, nmax)
    check(bits, s)
    print('N S_N E_N T_N T_N/N^3 (last column rounded to 12 decimals)')
    for j in range(10, 21):
        n = 1 << j
        e, t = test_window(s, n)
        with localcontext() as ctx:
            ctx.prec = 32
            print(n, s[n], e, t, f'{Decimal(t) / n**3:.12f}')


if __name__ == '__main__':
    main()
