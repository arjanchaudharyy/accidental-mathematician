"""Audit TwoSteps.md against both mask cycles and truncated Euler products."""
from fractions import Fraction


def pentagonal(j):
    m = (j + 1) // 2
    return m * (3 * m + (1 if j % 2 == 0 else -1)) // 2


def triangular(j):
    return j * (j + 1) // 2


def cycle(h, M, b, period, translation, expected, slopes):
    mask = 0
    weights = []
    for j in range(2 * period):
        assert (h(j + period) - h(j)) % M == translation
        assert h(j + 1) - h(j) == (j + 1) * slopes[j % 2]
        mask ^= (1 << (h(j) % M)) | (1 << ((h(j) + b) % M))
        weights.append(mask.bit_count())
        if (j + 1) % period == 0:
            assert mask == 0
    assert weights == expected * 2
    num = sum(w * slopes[j % 2] for j, w in enumerate(expected))
    den = M * sum(slopes) * (period // 2)
    return Fraction(num, den)


def lift(v, n):
    # Apply f -> E(q) f(q^2) without using pentagonal or Jacobi expansions.
    mask = (1 << n) - 1
    out = sum(((v >> i) & 1) << (2 * i) for i in range((n + 1) // 2))
    for k in range(1, n):
        out = (out ^ (out << k)) & mask
    return out


def by_intervals(h, M, b, n):
    mask = j = value = 0
    for i in range(n):
        if i == h(j):
            mask ^= (1 << (i % M)) | (1 << ((i + b) % M))
            j += 1
        value |= ((mask >> (i % M)) & 1) << i
    return value


if __name__ == '__main__':
    if not __debug__:
        raise ValueError('Run with assertions enabled')
    first = cycle(pentagonal, 8, 6, 16, 4,
                  [2,4,4,6,4,4,6,4,6,4,4,6,4,4,2,0], (1, Fraction(1, 2)))
    second = cycle(triangular, 16, 12, 32, 0,
                   [2,4,6,8,8,8,8,8,8,8,8,8,6,4,2,0] * 2, (1, 1))
    assert first == Fraction(1, 2) and second == Fraction(3, 8)
    n = 16384
    f = 9 * ((1 << n) - 1) // 15
    g = lift(f, n)
    assert g == by_intervals(pentagonal, 8, 6, n)
    assert lift(g, n) == by_intervals(triangular, 16, 12, n)
    print(f'Cycle densities {first}, {second}. Both stages agree through degree {n-1}.')
