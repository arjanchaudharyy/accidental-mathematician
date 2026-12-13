"""Reject incomplete or expanded trust reports, even on a successful build."""

import re
import sys

NAMES = {
    "extrema_exist",
    "extremal_ratio",
    "extremal_attained",
    "runner_bound",
    "runner_iff",
    "runner_attained",
}
NAMES = {"PathRatio." + n for n in NAMES} | {
    "Partitions.tabulated",
    "Partitions.finite_exact",
    "Partitions.shortlist",
    "Partitions.four_fail",
    "Partitions.power125",
    "Partitions.power49",
    "Partitions.all_twenty",
    "Partitions.five_iff",
    "Partitions.extra275",
    "Universal.certificate",
    "Universal.witness",
    "Universal.lower_bound",
    "Universal.early_odd",
    "Universal.obstruction",
    "PartitionBits.computed",
    "Universal.parities",
    "Universal.nine_pass",
    "Universal.at_least_ten",
    "DelayProof.large_prime",
    "DelayProof.period",
    "DelayProof.layers239",
    "DelayProof.layers3",
    "DelayProof.choose_index",
    "DelayProof.before",
    "DelayProof.test_iff",
    "DelayProof.at_layer",
    "DelayProof.exact_cube",
    "DelayProof.exact_delay",
    "DelayProof.unbounded",
    "DelayProof.no_cutoff",
    "UniformReturn.simultaneous",
    "UniformReturn.Space.oddExponent",
    "Ordinary.enumeration",
    "Ordinary.leading",
    "Ordinary.examples",
    "Ordinary.reindex",
    "Ordinary.transfer",
    "Ordinary.sieve",
    "Ordinary.bridge",
    "Ordinary.arbitrarily_late",
    "Ordinary.no_cutoff",
    "ShortReturn.certificate",
    "ShortReturn.period",
    "ShortReturn.layers",
    "ShortReturn.shorter",
    "ShortReturn.partition_delay",
}
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}
seen = set()
for line in sys.stdin:
    print(line, end="")
    match = re.fullmatch(
        r"'(\w+(?:\.\w+)+)' depends on axioms: \[(.*)\]", line.strip()
    )
    pure = re.fullmatch(r"'(\w+(?:\.\w+)+)' does not depend on any axioms", line.strip())
    if pure:
        seen.add(pure.group(1))
    if match:
        name, raw = match.groups()
        extra = set(raw.split(", ")) - ALLOWED
        if extra:
            sys.exit(f"Unexpected axioms for {name}: {extra}")
        seen.add(name)
if seen != NAMES:
    sys.exit(f"Unexpected or missing reports: {seen ^ NAMES}")
print(f"All {len(seen)} theorem reports passed the axiom allowlist.")
