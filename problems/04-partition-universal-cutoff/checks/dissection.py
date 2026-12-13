"""Check cleared coefficients using Euler recurrence, with p(0)=1."""
from math import isqrt


def partition_table(limit, modulus):
    shifts = [(k*(3*k+d)//2, (-1)**(k+1))
              for k in range(1, isqrt(limit)+2) for d in (-1, 1)]
    values = [1]
    for i in range(1, limit+1):
        total = 0
        for j, sign in shifts:
            if j > i:
                break
            total += sign * values[i-j]
        values.append(total % modulus)
    return values


def product(values, stride, power, modulus):
    out = values.copy()
    for j in range(stride, len(out), stride):
        for _ in range(power):
            for i in range(len(out)-1, j-1, -1):
                out[i] = (out[i]-out[i-j]) % modulus
    return out


for a, last in [(1, 500), (3, 250), (5, 32), (7, 1)]:
    step = 5**a
    offset = (19*step+1)//24
    m = 5*step
    p = partition_table(step*last+offset, m)
    lhs = product(p[offset::step], 1, 6, m)
    rhs = product([step*3**(a-1) % m]+[0]*last, 5, 5, m)
    if lhs != rhs:
        raise ValueError((a, next(i for i in range(last+1) if lhs[i] != rhs[i])))
    print(f"a={a}, modulus={m}, n=0..{last}, largest partition index={len(p)-1}, match")
