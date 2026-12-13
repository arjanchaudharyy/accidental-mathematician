# First failures of a proposed partition energy bound

[Proof note](First-Failures.pdf) · [Lean module](../lean/ParkinShanks/Witness.lean) · [Audit](../logs/first-failures-lean.txt) · [Scan](scan.txt) · [Checks](checks.txt)

Use S(n) = even count minus odd count for p(0), …, p(n−1), F(n) = sum of S(t)² from t = 1 to n and R(n) = (F(2n) − 4F(n))/n². The question concerns a sufficient condition developed in this project.

| Domain | First R > 4 | First R > 5 | Verification |
|---|---:|---:|---|
| Positive integers | 149 | 161 | Unconditional Lean proofs, including minimality |
| Powers of two | 536,870,912 | 536,870,912 | Exact finite computation outside Lean |

The maximum over 1 ≤ n ≤ 2³⁰ is 66129568906495229/11346156286766643 at n = 553,485,519. Thus 6 is the smallest integer constant on this finite interval, also when restricted to powers of two. This says nothing decisive about a later violation for 6.

## Kernel checks

Run from the repository root with Lean 4.19.0 and Python 3.

```sh
./scripts/witness.sh
python3 scripts/witness_standalone.py > /tmp/First-Failures.lean
lean /tmp/First-Failures.lean
python3 problems/07-parkin-shanks-conjecture/witness/small.py
```

The Lean file proves a general inverse-certificate theorem for bit strings of arbitrary length. It verifies a 322-bit certificate against the Euler product and connects those bits to the actual number of descending lists of parts. The certificate needs no trust in its generator. The proof of first failure uses kernel reduction. The separate Python script compares the certificate to exact integer partition counts.

The theorem dyadic_if has two explicit hypotheses about large energies. It does not verify those inputs. The theorems remove_start and growth_ceiling show that an eventual dyadic bound with some constant implies an all-dyadic bound with a possibly larger constant B, hence 4F(2ʲ) ≤ (4+jB)4ʲ. The paper argument on page two constructs a rearranged sequence violating every such bound while preserving all dyadic counts. It changes the input sequence and is outside Lean.

## Full external experiment

Run in this directory with GCC, OpenMP, Python 3 and NumPy. The temporary binary table consumes 256 MiB. The checksum below is for a little-endian machine.

```sh
set -eu
src="$PWD"
work=$(mktemp -d)
cd "$work"
g++ -O3 -march=native -std=c++17 -fopenmp "$src/reproduce.cpp" -o generate
g++ -O3 -march=native -std=c++17 -fopenmp "$src/inverse.cpp" -o inverse
export OMP_NUM_THREADS=8
./generate 31 > scan.txt
diff -u "$src/scan.txt" scan.txt
sha256sum parity.bin
./inverse 31 < parity.bin
python3 "$src/check.py" scan.txt
python3 "$src/maximum.py" parity.bin
```

- The generator uses the Jacobi recurrence over the field of two elements, P(q) = (sum of q to triangular powers) P(q⁴). Its two base cases are the one-bit and two-bit prefixes. It stores earlier coefficients in higher bits. The previous version used the opposite bit order.
- The inverse checker computes E(q)P(q) from Euler’s generalized pentagonal exponents. It verifies all coefficients below 2³¹, including the constant 1. A unit series has a unique inverse. This checks the generator with a different identity, with a shared binary file format.
- The scan uses two simultaneous prefix sums, signed 128-bit energies and exact cross multiplication. It guards the running energy below 2⁶⁶. The denominator is at most 2⁶⁰. Only positive ratio candidates are compared by multiplication.
- The NumPy verifier unpacks the file and recomputes sums in checked signed 64-bit chunks. For a proposed maximum p/q it checks qF(2n) ≤ 4qF(n)+pn² using Python integers. On a whole interval it compares the left side at the upper endpoint with the right side at the lower endpoint. It bisects whenever that comparison cannot certify strict inequality. This checks uniqueness independently of the scan's comparison code.
- Each D row contains n, S(n), F(n), S(2n), F(2n). Each FIRST row records C, n, F(n), F(2n). MAX gives the maximizing n, numerator and denominator before reduction. LAST_PASS_5 reports the last n in the range with R(n) ≤ 5.
