The path has the largest length ratio
AI-assisted research draft, 12 December 2026

Read Path-Ratio.pdf for the complete argument. The two images reproduce its pages.
The original conjecture appears after (40) at https://arxiv.org/pdf/2006.14069#page=31.
Priority has not been established. The proof is independent of the finite checks.

To repeat the exhaustive check with GCC, run
    g++ -std=c++17 -O3 all.cpp -o check
    ./check
Keep assertions enabled. Expected output (vertex count, connected labeled graphs)
3 4
4 38
5 728
6 26704
7 1866256

For each connected graph, the sum of edge lengths equals the sum of cut sizes
over prefixes of the layout. Each edge crosses exactly as many cuts as its length.
For every vertex subset S, the minimum cost of ordering S as a prefix is
cut(S) plus the least cost for S minus a single vertex. Take the greatest cost
instead to compute the maximum. Both initialize at zero for the empty set.
The tests use integer cross-products and check both directions of equality.

A separate Python check visits one graph per isomorphism class through n=7.
    python -m pip install networkx
    python verify.py
Expected total for n=3 to 7 inclusive is 994.

To typeset the proof with Typst, run
    typst compile path.typ Path-Ratio.pdf
