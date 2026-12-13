"""Direct check of both claims in Path-Ratio.pdf for n=2 through 8.
Tested with Python 3.12.16
python -m pip install numpy==2.3.5 networkx==3.7 pynauty==2.8.8.1
python Check-Layouts.py
Run with assertions enabled. The reported columns give vertex count, graph count,
labelings per graph, and the two largest ratios with their multiplicities.
Expected last line: 8 11117 40320 [(Fraction(31, 7), 1), (Fraction(33, 8), 1)]
"""

from itertools import combinations, permutations
from fractions import Fraction
from collections import Counter
import numpy as np
import pynauty as nauty
import networkx as nx

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def certificate(n, edges):
    adj = {i: [] for i in range(n)}
    for i, j in edges:
        adj[i].append(j)
        adj[j].append(i)
    return nauty.certificate(nauty.Graph(n, adjacency_dict=adj))


# Every connected graph has a vertex whose removal preserves connectivity.
# Extend each smaller graph by every nonempty neighborhood and deduplicate.
graphs = [[]]
for n in range(2, 9):
    unique = {}
    for g in graphs:
        for mask in range(1, 1 << (n - 1)):
            edges = g + [(i, n - 1) for i in range(n - 1) if (mask >> i) & 1]
            unique[certificate(n, edges)] = edges
    graphs = list(unique.values())
    assert len(graphs) == [0, 0, 1, 2, 6, 21, 112, 853, 11117][n]
    pairs = list(combinations(range(n), 2))
    layouts = np.array(list(permutations(range(n))), dtype=np.int16)
    distances = np.array([abs(layouts[:, i] - layouts[:, j]) for i, j in pairs])
    path = certificate(n, list(nx.path_graph(n).edges()))
    second = set()
    if n >= 5:
        for a in range(1, n - 2):
            b = n - 2 - a
            if n % 2 == 0 and (a % 2 or b % 2):
                continue
            second.add(
                certificate(n, list(nx.path_graph(n - 1).edges()) + [(a, n - 1)])
            )
    counts = Counter()
    for base in range(0, len(graphs), 100):
        batch = graphs[base : base + 100]
        totals = (
            np.array([[p in g for p in pairs] for g in batch], dtype=np.int16)
            @ distances
        )
        for g, lo, hi in zip(batch, totals.min(axis=1), totals.max(axis=1)):
            score = Fraction(int(hi), int(lo))
            counts[score] += 1
            key = certificate(n, g)
            if key == path:
                assert score == Fraction(n * n // 2 - 1, n - 1)
            elif n >= 5:
                q = Fraction(n + 1, 2) - Fraction(3, n)
                assert score <= q and (score == q) == (key in second)
            else:
                assert score < Fraction(n * n // 2 - 1, n - 1)
    print(
        n,
        len(graphs),
        len(layouts),
        sorted(counts.items(), reverse=True)[:2],
        flush=True,
    )
