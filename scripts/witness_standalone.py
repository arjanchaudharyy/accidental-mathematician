"""Print a standalone Lean 4.19 proof using only Std."""
from pathlib import Path
repo=Path(__file__).resolve().parents[1]
LIBS = {"PathRatio": "problems/01-path-ratio-conjecture", "FiveTerm": "problems/03-partition-five-term-test",
        "Cutoff": "problems/04-partition-universal-cutoff", "ParkinShanks": "problems/07-parkin-shanks-conjecture",
        "Prediction": "problems/08-partition-parity-prediction"}
def source(module):
    """Path of a project module such as Cutoff.Ordinary."""
    lib = module.split('.')[0]
    return repo / LIBS[lib] / 'lean' / (module.replace('.', '/') + '.lean')
print("import Std")
for name in ("Cutoff.Ordinary ParkinShanks.ParkinShanks Cutoff.EulerBridge ParkinShanks.Frobenius "
             "ParkinShanks.Scale ParkinShanks.Omit ParkinShanks.Envelope ParkinShanks.Witness").split():
    path=source(name)
    print('\n--',path.relative_to(repo))
    for line in path.read_text().splitlines():
        if not line.startswith("import "):
            print(line)
print((repo/'problems/07-parkin-shanks-conjecture/witness/Audit.lean').read_text().split('\n',1)[1])
