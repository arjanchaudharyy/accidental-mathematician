"""Cross-check both witnesses with Euler's pentagonal theorem."""
from pathlib import Path
import sys

from parity import parity, odd_steps

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'problems/03-partition-five-term-test/search'))
from search import partitions

small = partitions(47724)
residues = [small[5390*k+4604] % 5390 for k in range(9)]
if residues != [0]*8 + [2695]:
    raise ArithmeticError('failed the exact witness')
print('5390, 4604 residues', residues)
m, r = 1434818, 1404926
d = m//2
if (d, r-d) not in set(odd_steps(d)) or d != 49*11**4 or (24*r-1) % d:
    raise ArithmeticError('check the classical congruence hypotheses')
bits = parity(9*m+r).to_bytes((9*m+r)//8+1, 'little')


def bit(i):
    return (bits[i//8] >> (i % 8)) & 1


if any(v % 2 != bit(i) for i, v in enumerate(small)):
    raise ArithmeticError('parity and exact recurrence disagree')
print('Parity agrees with the exact recurrence on 47,725 coefficients.')
for k in range(10):
    i = m*k+r
    if bit(i) != int(k == 9):
        raise ArithmeticError('unexpected parity')
    print(f'k={k} index={i} parity={bit(i)} residue={bit(i)*d}')
