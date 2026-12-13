# accidental-mathematician

I asked GPT to help me solve a conjecture because I wanted to larp as a mathematician on Twitter. This is where you can check the math.

[![Verify](https://github.com/arjanchaudharyy/accidental-mathematician/actions/workflows/verify.yml/badge.svg)](https://github.com/arjanchaudharyy/accidental-mathematician/actions/workflows/verify.yml)

| # | Question | Status | How it is checked |
| --- | --- | --- | --- |
| [01](#01--which-graph-stretches-the-most) | Does the path maximize $D_{\max}/D_{\min}$? (Ferrer-i-Cancho, Gómez-Rodríguez, Esteban) | Proved for all connected graphs. Runner-up classified. | Lean, standard axioms only. Exhaustive search on 2–8 vertices. |
| [02](#02--prime-gaps) | A proposed prime-divisor bound inside prime gaps (MathOverflow 376217) | Two explicit counterexamples. Analytic draft unreviewed. | Python, exact integer arithmetic |
| [03](#03--five-terms-settle-32895-partition-progressions) | Partition progressions with steps 2–256 | Five terms decide all 32,895 cases. | Lean finite classification. Infinite step uses stated classical hypotheses. Python cross-check. |
| [04](#04--could-one-test-work-for-every-modulus) | Lower bound for a universal cutoff | At least ten. A later numerical search raises it to eleven. | Lean with stated hypotheses. Two independent computations. |
| [05](#05--arbitrarily-late-failures) | Is there a universal finite cutoff? | Proposed proof that none exists. Review pending. | Lean, conditional on three modular-form hypotheses |

Every check runs again in GitHub Actions on each push. The recorded logs are in [`evidence/`](evidence).

**Start here** · [No universal cutoff](results/no-cutoff/Short-Proof.pdf) · [Graph proof](docs/graph-proof.md) · [Lean statements](Audit.lean) · [Verification log](evidence/lean.txt) · [Research questions](experiments/partitions/README.md)

## 01 · Which graph stretches the most?

Give each vertex a different label from 1 to $N$. An edge costs the absolute difference of its labels. Add those costs, then compare the largest possible total with the smallest. Which connected simple graph has the biggest ratio?

![Maximum-cost labelings for eight vertices. The path scores 31/7. The tripod with arms 1, 2, and 4 scores 33/8.](docs/eight.svg)

**The path wins uniquely.** Ferrer-i-Cancho, Gómez-Rodríguez and Esteban conjectured this for trees [after equation (40), page 31](https://arxiv.org/pdf/2006.14069#page=31). The Lean development covers every connected simple graph on $N\ge2$ vertices.

$$
\frac{D_{\max}}{D_{\min}}\le\frac{\lfloor N^2/2\rfloor-1}{N-1}.
$$

**Second place also has an exact answer.** For $N\ge5$, among all graphs other than the path, the largest ratio is

$$
\frac{N+1}{2}-\frac{3}{N}.
$$

Every tie is a tripod with arms of lengths $1,a,b$, where $a,b\ge1$ and $a+b=N-2$. For even $N$, both $a$ and $b$ must be even. Each eligible tripod attains the bound.

| Claim | Lean declaration |
| --- | --- |
| Both optima exist | [extrema_exist](Research/Extrema.lean) |
| Upper bound and unique maximizer | [extremal_ratio](Research/Extrema.lean) |
| A path realizes both costs | [extremal_attained](Research/Extrema.lean) |
| Runner-up bound for all nonpaths | [runner_bound](Research/Runner.lean) |
| All runner-up shapes in both directions | [runner_iff](Research/Classification.lean) |
| A runner-up exists at every eligible size | [runner_attained](Research/Example.lean) |

**Independent check.** Denys Piven formalized the argument for trees separately, in Lean 4 with Mathlib. That repository also proves the second-place bound for trees and checks every tree up to 16 vertices. See [DenysPiven/Path-Ratio-Conjecture](https://github.com/DenysPiven/Path-Ratio-Conjecture).

Lean uses $n=N-1$ and labels $0,\ldots,n$. [Read the definition guide](docs/graph-proof.md) to compare the theorem statements with the question. The [original two-page note](results/path-ratio/Path-Ratio.pdf) takes a different proof route.

### Verify locally

With [Lean via elan](https://lean-lang.org/install/) and Python 3 installed, run from the repository root.

```sh
./scripts/formal.sh
```

The pinned Lean 4.19.0 project depends only on Std. The script builds the proofs, audits the axiom dependencies of 52 selected results and replays the declarations in two fresh Lean processes. The first checks the large parity computation against Std. The second imports that checked module and replays all remaining project declarations. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Allow several minutes and preferably 16 GB RAM for a clean build. See [recorded output](evidence/lean.txt).

For a separate computational cross-check on Linux with Python 3.12 and GCC, run

```sh
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
./scripts/finite.sh
```

The direct check scores every labeling of each connected graph up to isomorphism on 2–8 vertices. At eight vertices alone this means 11,117 graphs times 40,320 permutations, or 448,237,440 evaluations. A separate subset algorithm checks 1,893,730 connected labeled graphs on 3–7 vertices. [See the outputs](evidence/finite.txt).

## 02 · Prime gaps

[Two explicit counterexamples](results/prime-gaps/README.md) to a proposed prime-divisor bound. Python checks the finite examples. The analytic extensions in the accompanying draft are unreviewed and have no Lean proof here.

## 03 · Five terms settle 32,895 partition progressions

For steps 2 through 256, checking the first five values of $p(mk+r)$ for divisibility by $m$ gives the exact all-index answer. Four terms miss two counterexamples. **All 20 survivors follow from classical results.** A separate Python scan extends the cutoff through 374. At step 375 and offset 124, the sixth term breaks it.

[Read the proof and all 20 offsets](results/partitions/README.md) · [Lean verification](Research/PartitionProof.lean) · [Independent check](evidence/partitions.txt)

Lean checks the finite classification against Euler's recurrence. The infinite implication uses explicit hypotheses for the classical congruences and generating series expansions. See the proof for the exact boundary.

[Search the partition function](experiments/partitions/README.md) for progressions whose terms are divisible by the step size. [Baseline](experiments/partitions/baseline/report.md) · [Exact failure records](experiments/partitions/baseline/witnesses.csv)

GitHub Actions runs [verification](.github/workflows/verify.yml) on pushes and pull requests. A separate [scheduled search](.github/workflows/search.yml) tests a block of moduli every six hours when enabled. It uploads reports for review. It never commits results or announces a discovery automatically.

## 04 · Could one test work for every modulus?

**Nine terms can all pass and the tenth can fail.** Take $m=1434818$ and $r=1404926$. The first nine values of $p(mk+r)$ are divisible by $m$. The tenth leaves remainder **717409**.

This was our first lower bound of ten. A later [numerical search](results/universal/README.md#extended-parity-search) found ten passes and a failure on term eleven. Section 05 proposes a general proof. Two different computations agree on the ten parity bits. The Lean lower bound uses explicit hypotheses connecting the bit computation to partitions and supplying the two classical congruences.

[Proof and literature review](results/universal/README.md) · [Lean statement](Research/Tenth.lean) · [Independent check](evidence/universal.txt)

## 05 · Arbitrarily late failures

**Proposed result — no universal finite cutoff.** Our proposed proof combines published results of Lovejoy and Ono with a theorem of Chen, Du, Hou and Sun. For every prime $Q>120$, the construction gives a reduced offset and a step equal to the modulus for which the first failing index is $\lfloor 19Q/120\rfloor$. With $Q=1009$, for example, the first 159 tests pass and the 160th fails.

[Two-page proof](results/no-cutoff/Short-Proof.pdf) · [Scope and sources](results/no-cutoff/README.md) · [Lean proof with hypotheses](Research/ShortReturn.lean) · [Single-file Lean export](results/no-cutoff/NoCutoff.lean)

Lean counts ordinary partitions and proves the implication from [three explicit modular-form hypotheses](results/no-cutoff/Lean.md). The hypotheses themselves remain unproved in Lean. Independent review and priority checks remain outstanding.

## Review and attribution

Arjan Chaudhary initiated and directed the project. OpenAI models generated the proposed arguments, formalization, and verification code. The source problems are credited in each entry. Machine checking establishes the formal statements relative to Lean's definitions and foundations. Historical priority and independent human review remain open questions.

Know an earlier proof, see a mismatch, or have a hard problem? [Contributions and review](CONTRIBUTING.md).
