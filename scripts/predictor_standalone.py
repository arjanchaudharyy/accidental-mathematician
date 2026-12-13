"""Emit a Lean 4.19 file using only Std and the generated certificate."""
from pathlib import Path
repo=Path(__file__).resolve().parents[1]
LIBS = {"PathRatio": "problems/01-path-ratio-conjecture", "FiveTerm": "problems/03-partition-five-term-test",
        "Cutoff": "problems/04-partition-universal-cutoff", "ParkinShanks": "problems/07-parkin-shanks-conjecture",
        "Prediction": "problems/08-partition-parity-prediction"}
def source(module):
    """Path of a project module such as Cutoff.Ordinary."""
    lib = module.split('.')[0]
    return repo / LIBS[lib] / 'lean' / (module.replace('.', '/') + '.lean')
print('import Std\n-- Run with lean -s 131072 Partition-Filter.lean')
for path in [source(s) for s in
             'Cutoff.Ordinary Cutoff.EulerBridge ParkinShanks.Frobenius Prediction.BitFilter Prediction.PeriodicLoss Prediction.FilterExample'.split()]+[repo/'problems/08-partition-parity-prediction/predictors/Audit.lean']:
    print('\n--',path.relative_to(repo))
    for line in path.read_text().splitlines():
        if not line.startswith('import '):
            print(line)
