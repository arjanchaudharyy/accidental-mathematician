#!/usr/bin/env bash
# Rerun the large problem 07 computations (about 15 minutes on a 4-core CI runner).
# Each output overwrites its committed log. CI then runs `git diff --exit-code`.
set -euo pipefail
cd "$(dirname "$0")/.."
P7=$PWD/problems/07-parkin-shanks-conjecture
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
omp=-fopenmp
echo 'int main(){}' > "$work/t.cpp"
g++ -fopenmp "$work/t.cpp" -o "$work/t" 2>/dev/null || omp=

echo 'Partition parity energy through 2^27'
g++ -std=c++17 -O3 "$P7/contraction/dyadic.cpp" -o "$work/dyadic"
"$work/dyadic" 27 > "$P7/contraction/energy27.txt"

echo 'Partition parity energy through 2^30'
g++ -std=c++17 -O3 $omp "$P7/extended/tiled.cpp" -o "$work/tiled"
"$work/tiled" 30 > "$P7/extended/energy30.txt"

echo 'First failures: parity scan through 2^31 and inverse check'
g++ -std=c++17 -O3 $omp "$P7/witness/reproduce.cpp" -o "$work/generate"
g++ -std=c++17 -O3 $omp "$P7/witness/inverse.cpp" -o "$work/inverse"
(cd "$work" && ./generate 31 > scan.txt)
cp "$work/scan.txt" "$P7/witness/scan.txt"
{
  (cd "$work" && { sha256sum parity.bin 2>/dev/null || shasum -a 256 parity.bin; } && ./inverse 31 < parity.bin)
  python3 "$P7/witness/check.py" "$work/scan.txt"
  python3 "$P7/witness/maximum.py" "$work/parity.bin"
  python3 "$P7/witness/small.py"
} > "$P7/witness/checks.txt"
echo 'Large computations finished.'
