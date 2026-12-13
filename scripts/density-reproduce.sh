#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
d=problems/08-partition-parity-prediction/rigidity
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
sha256sum -c "$d/SHA256SUMS"
python3 scripts/rigidity_standalone.py > "$tmp/Partition-Density.lean"
(cd "$tmp" && sha256sum -c -) < "$d/standalone.sha256"
./scripts/rigidity.sh
lean "$tmp/Partition-Density.lean" | python3 "$d/audit.py"
python3 "$d/independent.py" > "$tmp/finite.txt"
diff -u "$d/finite.txt" "$tmp/finite.txt"
echo "Standalone audit and finite replication passed."
if [[ ${1:-} == --paper ]]; then
  cp "$d/Partition-Density.tex" "$tmp/"
  (cd "$tmp"; export SOURCE_DATE_EPOCH=1797120000 FORCE_SOURCE_DATE=1 TZ=UTC
   for run in 1 2; do
     pdflatex -halt-on-error -interaction=nonstopmode Partition-Density.tex > build.log || { tail -30 build.log; exit 1; }
   done)
  if cmp -s "$tmp/Partition-Density.pdf" "$d/Partition-Density.pdf"; then
    echo "Identical PDF."
  else
    echo "PDF bytes differ. Comparing extracted text using the local Poppler version."
    pdftotext "$tmp/Partition-Density.pdf" "$tmp/new.txt"
    pdftotext "$d/Partition-Density.pdf" "$tmp/old.txt"
    diff -u "$tmp/old.txt" "$tmp/new.txt"
  fi
fi
