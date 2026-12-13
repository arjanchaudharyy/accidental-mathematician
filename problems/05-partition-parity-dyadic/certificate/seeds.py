"""Construct and independently verify Frobenius seeds. Python 3.10+, no packages.

Run python3 seeds.py --write to regenerate seeds.txt and summary.txt.
Run python3 seeds.py to audit seeds.txt without trusting the search or summary.
The audit needs only the small prime pairs, never the limiting prime density.
"""
from argparse import ArgumentParser
from math import gcd, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
SEEDS = HERE / "seeds.txt"
SUMMARY = HERE / "summary.txt"
BOUND = 32000
MODULI = tuple(1 << i for i in range(2, 13))
HEADER = "D r d s"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def primes(n):
    sieve = bytearray([1]) * (n + 1)
    for k in range(2, isqrt(n) + 1):
        if sieve[k]:
            for m in range(k * k, n + 1, k):
                sieve[m] = 0
    return [p for p in range(5, n + 1) if sieve[p]]


def theta_powers(n):
    # C(q) = sum q^(u^2) for positive u coprime to 6, over F2.
    # Row j has bit k equal to [q^(j+24*k)] C^j. Higher bits cannot
    # influence the coefficients used in the search.
    shifts = [(u*u-1)//24 for u in range(1, isqrt(n)+1) if gcd(u, 6)==1]
    rows = [1]
    for j in range(1, 4 * max(MODULI)):
        v = 0
        for k in shifts:
            v ^= rows[-1] << k
        rows.append(v & ((1 << (1 + (n-j)//24)) - 1))
    return rows


def search():
    rows = theta_powers(BOUND)
    ps = primes(BOUND)
    yield HEADER
    for D in MODULI:
        a = 4*D
        # For a pair (d,s) the dot product aligns j on the d side
        # with a-j on the s side. Only one residue mod 24 is possible.
        seen = {i: [] for i in range(24)}
        found = {}
        for s in ps:
            first = s % 24
            vector = sum(((rows[j] >> ((s-j)//24)) & 1) << i
                         for i, j in enumerate(range(first, min(a, s+1), 24)))
            if not vector:
                continue
            partner = (a-s) % 24
            if not seen[partner]:
                seen[first].append((s, vector))
                continue
            width = (a-first-partner)//24 + 1
            reverse = int(format(vector, f"0{width}b")[::-1], 2)
            for d, left in seen[partner]:
                if (left & reverse).bit_count() % 2:
                    r = ((d*(s-a)+1)//24) % D
                    found.setdefault(r, (d,s))
            if len(found) == D:
                break
            seen[first].append((s, vector))
        require(len(found) == D, f"Insufficient search range for D={D}")
        for r in range(D):
            d, s = found[r]
            yield f"{D} {r} {d} {s}"


def audit_powers(n):
    # Independent Euler product in x = q^24, E(x) = product (1+x^k).
    # No pentagonal-number or theta-series identity is needed here.
    # Compute E^j by E^(2h) = E^h(x^2), E^(2h+1) = E(x) E^h(x^2).
    lim = n//24
    mask = (1 << (lim+1))-1
    E = 1
    for k in range(1, lim+1):
        E = (E ^ (E<<k)) & mask
    shifts = [k for k in range(lim+1) if (E>>k)&1]
    rows = [1, E]
    for j in range(2, 4*max(MODULI), 2):
        # Interpose one zero between consecutive bits of E^(j/2).
        even = int("0".join(bin(rows[j//2])[2:]), 2) & mask
        odd = 0
        for k in shifts:
            odd ^= even << k
        rows.extend((even, odd & mask))
    return rows


def audit(lines):
    require(lines[0] == HEADER, "Incorrect header")
    data = [tuple(map(int, line.split())) for line in lines[1:]]
    require([(D,r) for D,r,d,s in data] ==
            [(D,r) for D in MODULI for r in range(D)], "Coverage mismatch")
    used = {p for D,r,d,s in data for p in (d,s)}
    for p in used:
        require(5 <= p <= BOUND and all(p%k for k in range(2,isqrt(p)+1)),
                f"Invalid prime {p}")
    rows = audit_powers(max(used))
    largest = {D: 0 for D in MODULI}
    for D, r, d, s in data:
        a = 4*D
        require(d != s and (d+s-a)%24 == 0, (D,r,"support"))
        for x,y in ((d,s),(s,d)):
            require((x*(y-a)+1-24*r)%(24*D) == 0, (D,r,"localization"))
        # Direct scalar sum, with the zero coefficients at negative
        # powers excluded. The previous support check handles a-j.
        R = 0
        for j in range(d%24, min(d+1,a), 24):
            if a-j <= s:
                R ^= (rows[j] >> ((d-j)//24)) & (rows[a-j] >> ((s-a+j)//24)) & 1
        require(R == 1, (D,r,"Faber correction"))
        largest[D] = max(largest[D], d, s)
    return ("Finite seed audit passed. Each pair has R = 1 in F2.\n"
            "D       a    classes    largest prime\n" +
            "".join(f"{D:4} {4*D:5} {D:10} {largest[D]:16}\n" for D in MODULI) +
            f"Checked {len(data)} pairs in {len(MODULI)} moduli.\n")


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true", help="rebuild both text files")
    args = cli.parse_args()
    lines = list(search()) if args.write else SEEDS.read_text().splitlines()
    result = audit(lines)
    if args.write:
        SEEDS.write_text("\n".join(lines) + "\n")
        SUMMARY.write_text(result)
    print(result, end="")
