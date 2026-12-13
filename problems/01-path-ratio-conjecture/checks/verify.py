import networkx as nx

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
from fractions import Fraction as F
from collections import Counter


def costs(g):
    n = len(g)
    bit = [sum(1 << j for j in g[i]) for i in range(n)]
    low = [0]
    high = [0]
    cut = [0]
    for s in range(1, 1 << n):
        t = s & (s - 1)
        i = (s ^ t).bit_length() - 1
        cut.append(cut[t] + bit[i].bit_count() - 2 * (bit[i] & t).bit_count())
        sub = [s ^ (1 << a) for a in range(n) if s >> a & 1]
        low.append(cut[s] + min(low[a] for a in sub))
        high.append(cut[s] + max(high[a] for a in sub))
    return F(high[-1], low[-1])


def check(g):
    n = len(g)
    score = costs(g)
    path = nx.is_tree(g) and max(dict(g.degree()).values()) == 2
    assert (score == F(n * n // 2 - 1, n - 1)) == path
    if path:
        return
    if n < 5:
        assert score < F(n * n // 2 - 1, n - 1)
        return
    q = F(n + 1, 2) - F(3, n)
    assert score <= q
    spider = False
    if nx.is_tree(g) and sum(d == 1 for v, d in g.degree()) == 3:
        h = next(v for v, d in g.degree() if d == 3)
        arms = sorted(nx.shortest_path_length(g, h, v) for v, d in g.degree() if d == 1)
        spider = arms[0] == 1 and (n % 2 == 1 or arms[1] % 2 == 0)
    assert (score == q) == spider


c = Counter()
for g in nx.graph_atlas_g():
    if len(g) >= 3 and nx.is_connected(g):
        check(g)
        c[len(g)] += 1
print(c, sum(c.values()))
