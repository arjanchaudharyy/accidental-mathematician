"""Python 3, no dependencies. Exact finite certificates only. Run without -O."""

from math import isqrt, log, sqrt

if not __debug__:
    raise RuntimeError("Enable assertions")
N = 1923983
prime = bytearray([1]) * (N + 1)
prime[0:2] = bytes(2)
for q in range(2, isqrt(N) + 1):
    if prime[q]:
        prime[q * q :: q] = bytes((N - q * q) // q + 1)
primes = [i for i in range(N + 1) if prime[i]]


def factors(m):
    out = []
    for d in range(2, isqrt(m) + 1):
        while m % d == 0:
            out.append(d)
            m //= d
    if m > 1:
        out.append(m)
    return out


for n, left, right, total, count, exponent, multiple in [
    (227, 1433, 1439, 1854, 9, 5, 1),
    (143688, 1923979, 1923983, 1699527, 6, 11, 3),
]:
    assert primes[n - 1 : n + 1] == [left, right]
    F = set()
    for m in range(left + 1, right):
        f = factors(m)
        print(m, f)
        assert all(prime[q] for q in f)
        F.update(f)
    assert (sum(F), len(F)) == (total, count)
    # e < 14/5, so log(n) > exponent. All decisions use integers.
    assert 14**exponent < n * 5**exponent
    assert total**2 * exponent > (multiple * 2 * n * count) ** 2
    print(n, sorted(F), total / count, "vs", 2 * n / sqrt(log(n)))
print("Both certificates passed. The asymptotic results require the written proofs.")
