"""Finite convention checks. No assertion here replaces a modular-form theorem."""
from math import gcd, isqrt, pi
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'problems/03-partition-five-term-test/search'))
from search import partitions


def coefficients(n):
    # E(q)^19 = E(q) E(q)^3 E(q^5)^3 mod 5. Pack the nonnegative
    # residues in base 2^32 and use integer multiplication for convolution.
    e, cube, raised = ([0] * (n+1) for _ in range(3))
    e[0] = 1
    j = 1
    while (g := j*(3*j-1)//2) <= n:
        e[g] = (-1)**j % 5
        if g+j <= n:
            e[g+j] = e[g]
        j += 1
    j = 0
    while (t := j*(j+1)//2) <= n:
        cube[t] = (-1)**j * (2*j+1) % 5
        if 5*t <= n:
            raised[5*t] = cube[t]
        j += 1
    # Every pair of nonzero indices in the last two factors fixes the first.
    if 4**3 * sum(map(bool, cube)) * sum(map(bool, raised)) >= 2**32:
        raise ArithmeticError('increase the slot width')

    def pack(row):
        return int.from_bytes(b''.join(x.to_bytes(4, 'little') for x in row), 'little')

    value = pack(e) * pack(cube) * pack(raised)
    packed = (value & ((1 << (32*(n+1)))-1)).to_bytes(4*(n+1), 'little')

    def coeff(s):
        if s < 19 or s % 24 != 19:
            return 0
        i = (s-19)//24
        if i > n:
            raise IndexError(s)
        return int.from_bytes(packed[4*i:4*i+4], 'little') % 5
    return coeff


def check():
    limit = 19**5
    A = coefficients(limit//24)
    if A(19) != 1:
        raise ArithmeticError('leading term')
    p = partitions(20000)
    count = 0
    for a in (1, 3, 5):
        for s in range(19, limit+1, 24):
            y, rem = divmod(5**a*s+1, 24)
            if y >= len(p):
                break
            if rem or (p[y] - 5**a*3**(a-1)*A(s)) % 5**(a+1):
                raise ArithmeticError((a, s, y))
            count += 1
    print('Lovejoy-Ono normalization checks', count)
    count = 0
    for q in (7, 11, 13, 17, 19, 23, 29, 31):
        sign = 1 if pow(15, (q-1)//2, q) == 1 else -1
        for x in range(1, limit//(q**3)+1):
            back = A(x//q) if x % q == 0 else 0
            if A(q**3*x) != (sign*(1+q)*A(q*x) - q*back) % 5:
                raise ArithmeticError((q, x))
            count += 1
    print('Transfer checks including zero coefficients', count)
    if A(19**5) != 1:
        raise ArithmeticError('cube recovery')
    print('Q=19 cube recovery A(19^5) = 1')
    # For each prime, check the first multiple by direct enumeration.
    for q in (127, 149, 239, 1009, 10007, 6315839):
        if any(q % d == 0 for d in range(2, isqrt(q)+1)):
            raise ArithmeticError('nonprime')
        j, c = divmod(19*q, 120)
        if next(k for k in range(q) if (120*k+c) % q == 0) != j:
            raise ArithmeticError('offset')
        print(f'Q={q} c={c} j={j}')
    sizes = [sum(gcd(u, 30) == 1 and 19*u//120 == i for u in range(1,120))
             for i in range(19)]
    if sizes.count(1) != 6 or sizes.count(2) != 13:
        raise ArithmeticError('squarefree classes')
    alpha = 75/(8*pi**2)
    print('Squarefree lower bound expression, numerical approximation',
          (32*alpha-13*alpha**2)/19)


if __name__ == '__main__':
    check()
