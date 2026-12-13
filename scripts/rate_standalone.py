"""Concatenate only dependencies of the partition error bound (Lean 4.19.0)."""
from pathlib import Path
repo=Path(__file__).resolve().parents[1]
LIBS = {"PathRatio": "problems/01-path-ratio-conjecture", "FiveTerm": "problems/03-partition-five-term-test",
        "Cutoff": "problems/04-partition-universal-cutoff", "ParkinShanks": "problems/07-parkin-shanks-conjecture",
        "Prediction": "problems/08-partition-parity-prediction"}
def source(module):
    """Path of a project module such as Cutoff.Ordinary."""
    lib = module.split('.')[0]
    return repo / LIBS[lib] / 'lean' / (module.replace('.', '/') + '.lean')
seen=set()
def emit(name):
    if name in seen: return
    seen.add(name)
    text=source(name).read_text()
    for line in text.splitlines():
        if line.startswith('import ') and line.split()[1].split('.')[0] in LIBS:
            emit(line.split()[1])
    print('\n--',name)
    for line in text.splitlines():
        if not line.startswith('import '): print(line)
print('import Std')
emit('Prediction.UniformPrediction')
print('''
#print PartitionFilter.errors
#print PartitionFilter.delayed
#check PartitionFilter.LogD.mistake
#check PartitionFilter.odd_lower
#check PartitionFilter.periodic_lower
#check PartitionFilter.affine_lower
#check PartitionFilter.arbitrary_errors
#check PartitionFilter.memory_bound
#check PartitionFilter.trimmed
#print axioms PartitionFilter.memory_bound
#print axioms PartitionFilter.trimmed
#print axioms PartitionFilter.LogD.mistake
#print axioms PartitionFilter.odd_lower
#print axioms PartitionFilter.periodic_lower
#print axioms PartitionFilter.affine_lower
#print axioms PartitionFilter.arbitrary_errors''')
