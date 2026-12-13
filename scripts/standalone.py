"""Export just the conditional partition proof, with no dependencies beyond Std."""
from pathlib import Path

root = Path(__file__).resolve().parents[1] / "problems/04-partition-universal-cutoff/lean/Cutoff"
print("""import Std
/- Lean 4.19.0. Conditional theorem for ordinary partitions.
   The three unproved hypotheses are printed at the end of the file. -/
""")
for name in ("Universal", "Index", "Prime", "Orbit", "Return", "Combine",
             "NoCutoff", "FiniteReturn", "HeckeCycle", "Ordinary", "Bridge", "ShortReturn", "EulerBridge", "Repeat"):
    src = (root / (name + ".lean")).read_text()
    if name == "Universal":
        assert "\ndef width " in src
        src = src.split("\ndef width ")[0] + "\nend Universal\n"
    print("-- Cutoff/" + name + ".lean")
    print("\n".join(line for line in src.splitlines() if not line.startswith("import ")))
    print()
print("""#print Universal.Cutoff
#print Ordinary.OddSection
#print Ordinary.EtaHecke
#print UniformReturn.Space
#print Ordinary.SectionSpace
#check Ordinary.enumeration
#check UniformReturn.Space.oddExponent
#check Ordinary.arbitrarily_late
#check Ordinary.no_cutoff
#print axioms Ordinary.no_cutoff
#check ShortReturn.period
#check ShortReturn.partition_delay
#print axioms ShortReturn.partition_delay
#check Ordinary.spec
#print axioms Ordinary.spec
#check Ordinary.infinite_failures
#print axioms Ordinary.infinite_failures""")
