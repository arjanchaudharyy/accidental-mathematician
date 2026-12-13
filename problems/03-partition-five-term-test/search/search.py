"""Search p(mk+r) ≡ 0 (mod m) for 0 ≤ r < m, using exact integers.
For each candidate save either the FIRST failure or a finite survivor record.
"""

import argparse
import csv
from itertools import count
from pathlib import Path


def partitions(n):
    """Euler's pentagonal recurrence, with p(0) = 1."""
    terms = []
    for j in count(1):
        a = j * (3 * j - 1) // 2
        if a > n:
            break
        sign = 1 if j % 2 else -1
        terms.extend([(a, sign), (a + j, sign)])
    p = [1]
    for k in range(1, n + 1):
        value = 0
        for offset, sign in terms:
            if offset > k:
                break
            value += sign * p[k - offset]
        p.append(value)
    return p


def cross_check(p):
    """Independent coefficient expansion of the partition generating product."""
    n = min(1000, len(p) - 1)
    dp = [1] + [0] * n
    for part in range(1, n + 1):
        for i in range(part, n + 1):
            dp[i] += dp[i - part]
    if p[: n + 1] != dp:
        raise ArithmeticError("Independent generating function check failed")


def search(start, end, depth, dest):
    dest.mkdir(parents=True, exist_ok=True)
    values = partitions(depth * end - 1)
    cross_check(values)
    survivors = []
    total = 0
    latest = (-1, 0, 0)
    with (dest / "witnesses.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(["m", "r", "first_failing_k", "residue", "terms_requested"])
        for m in range(start, end + 1):
            for r in range(m):
                total += 1
                for k in range(depth):
                    residue = values[m * k + r] % m
                    if residue:
                        writer.writerow([m, r, k, residue, depth])
                        latest = max(latest, (k, m, r))
                        break
                else:
                    survivors.append((m, r))
                    writer.writerow([m, r, "", "", depth])
    for known in [(5, 4), (7, 5), (11, 6)]:
        if start <= known[0] <= end and known not in survivors:
            raise ArithmeticError(f"Lost a classical control: {known}")
    k, m, r = latest
    lines = [
        "# Partition congruence search",
        "",
        f"Moduli {start}–{end}. Tested k from 0 to {depth - 1}, stopping at the first failure per pair.",
        "",
        f"Of {total:,} pairs, {total - len(survivors):,} failed and {len(survivors)} passed this finite test.",
        "A survivor is a candidate. An infinite congruence needs its own proof.",
        "",
        f"One latest failure occurred at k = {k} for (m, r) = ({m}, {r}).",
        f"The value p({m * k + r}) leaves remainder {values[m * k + r] % m} modulo {m}.",
        "",
        "## Surviving pairs (m, r)",
        "",
        ", ".join(f"({m}, {r})" for m, r in survivors) or "None.",
        "",
    ]
    text = "\n".join(lines)
    (dest / "report.md").write_text(text)
    print(text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=int, default=2)
    parser.add_argument("--end", type=int, default=256)
    parser.add_argument("--depth", type=int, default=64)
    parser.add_argument(
        "--batch", type=int, help="Positive run number for a 64-modulus shard"
    )
    parser.add_argument("--out", type=Path, default=Path("run"))
    args = parser.parse_args()
    if args.batch is not None:
        if args.batch < 1:
            parser.error("Positive batch required")
        # A sweep covers 4096 moduli. Recheck at greater depth on each new sweep.
        sweep, shard = divmod(args.batch - 1, 64)
        args.start = 257 + 64 * shard
        args.end = args.start + 63
        args.depth = 12 + min(sweep, 20)
    if not 2 <= args.start <= args.end or args.depth < 1:
        parser.error("Use 2 <= start <= end and depth >= 1")
    search(args.start, args.end, args.depth, args.out)
