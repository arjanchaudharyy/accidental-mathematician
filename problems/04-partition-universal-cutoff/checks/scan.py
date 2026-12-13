"""Cross-check doubled Ramanujan moduli with a compiled Jacobi recurrence."""
import argparse
from collections import Counter
from pathlib import Path
import subprocess
import tempfile

from parity import odd_steps, parity


def evaluate(exe, n, pairs):
    rows = subprocess.run(
        [exe, str(n)],
        input="".join(f"{m} {r}\n" for m, r in pairs),
        text=True, check=True, stdout=subprocess.PIPE,
    ).stdout.splitlines()
    if len(rows) != len(pairs):
        raise ArithmeticError("Incomplete search")
    for (step, offset), row in zip(pairs, rows):
        k, m, r, i = map(int, row.split()[:4])
        if (m, r) != (step, offset) or m*k+r != i:
            raise ArithmeticError("Returned progression differs from requested one")
        yield k, m, r, i


def run(n):
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d) / "parity-search"
        src = Path(__file__).with_name("parity.cpp")
        subprocess.run(["g++", "-std=c++17", "-O3", "-march=native", "-fopenmp",
                        str(src), "-o", str(exe)], check=True)
        # Test every bit of an unevenly sized prefix spanning many word boundaries.
        end = 65537
        bits = parity(end).to_bytes(end//8+1, 'little')
        probes = [(end+1, i) for i in range(end+1)]
        for k, _, i, _ in evaluate(exe, end, probes):
            if int(k == 0) != (bits[i//8] >> (i % 8) & 1):
                raise ArithmeticError("Euler and Jacobi disagree")
        pairs = [(2*u, r) for u, x in odd_steps(n//20) for r in (x, x+u)]
        if len(set(pairs)) != len(pairs):
            raise ArithmeticError("Duplicate progressions")
        data = list(evaluate(exe, n, pairs))
        failures = [row for row in data if row[-1] <= n]
        pending = [row for row in data if row[-1] > n]
        print("Coefficient horizon", n)
        print("Selected progressions", len(pairs))
        print("First failure counts", sorted(Counter(k for k, *_ in failures).items()))
        print("Unresolved by horizon", len(pending))
        print("Late failures (k, m, r, index)")
        for row in sorted(failures, reverse=True)[:10]:
            print(*row)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=2000000000)
    n = parser.parse_args().n
    if not 20 <= n <= 12000000000:
        parser.error("choose a horizon from 20 through 12,000,000,000")
    run(n)
