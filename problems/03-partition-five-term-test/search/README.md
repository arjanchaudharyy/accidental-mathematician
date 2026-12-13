# Ramanujan-type partition congruences

For $m\ge2$ and $0\le r<m$, when does $p(mk+r)\equiv0\pmod m$ hold for every integer $k\ge0$? Here $p(n)$ counts unordered integer partitions and $p(0)=1$. This experiment tests only this matching-step-and-modulus family.

Background reading · [Ahlgren and Ono, Congruence properties for the partition function](https://pmc.ncbi.nlm.nih.gov/articles/PMC60793/).

## Reproduce the first sweep

From the repository root, run the following with Python 3.12.

```sh
python3 problems/03-partition-five-term-test/search/search.py
diff -ru problems/03-partition-five-term-test/search/baseline run
python3 problems/03-partition-five-term-test/search/search.py --batch 1
```

Euler's generalized pentagonal recurrence computes the values as exact integers. A separate generating product tests the first 1,001 coefficients when the sample is large enough. The classical pairs (5,4), (7,5), and (11,6) act as controls in batches where they occur.

The [baseline](baseline/report.md) checks 32,895 pairs. Among them, $(196,187)$ works for $k=0,1,2,3$ and fails at $k=4$. This is why a finite pass is only evidence. The [CSV](baseline/witnesses.csv) reports the first failing index and nonzero residue. Blank cells indicate survival through the requested depth. Known congruences are included.

## Scheduled investigation

The [workflow](../../../.github/workflows/search.yml) runs at minute 17 every six hours UTC after publication on a GitHub default branch with Actions enabled. It uses the workflow run number, including manual runs. Supply an explicit positive batch number to reproduce a missed block. A rerun of an existing run reuses its number.

Each sweep has 64 blocks of 64 moduli covering 257 through 4352 inclusive. Depth starts at 12 and rises by one term per sweep to 32. Thereafter blocks repeat at depth 32, so revisit the design before batch 1345. Each job uploads a CSV and Markdown report for 30 days. GitHub may delay or disable schedules. Save interesting results in a reviewed commit.

## Follow-up

[The baseline is classified](../README.md). All 20 survivors follow from published results. The five-term cutoff first fails at 375. A [larger example](../../04-partition-universal-cutoff/LOWER-BOUND.md) defeats all cutoffs through nine. The [no-cutoff argument](../../04-partition-universal-cutoff/README.md) constructs arbitrarily long delays.

For each new survivor, first check whether its divisibility follows by combining known congruences for the exact prime powers dividing the modulus. Then seek either one failing index or an all-index proof. Record dependencies, especially any modular-form or prime-power theorem used. A longer run alone never promotes a candidate to a theorem.
