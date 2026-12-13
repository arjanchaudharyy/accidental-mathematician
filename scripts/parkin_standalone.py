"""Generate a dependency-free copy except for Lean 4.19.0 Std."""
from pathlib import Path
repo = Path(__file__).resolve().parents[1]
print('import Std\n/- Bounds and reductions. The balance conjecture remains open. -/')
for name in ['problems/04-partition-universal-cutoff/lean/Cutoff/Ordinary.lean','problems/07-parkin-shanks-conjecture/lean/ParkinShanks/ParkinShanks.lean','problems/04-partition-universal-cutoff/lean/Cutoff/EulerBridge.lean','problems/07-parkin-shanks-conjecture/lean/ParkinShanks/Frobenius.lean','problems/07-parkin-shanks-conjecture/lean/ParkinShanks/Scale.lean','problems/07-parkin-shanks-conjecture/lean/ParkinShanks/Omit.lean','problems/07-parkin-shanks-conjecture/lean/ParkinShanks/Envelope.lean',
             'problems/07-parkin-shanks-conjecture/contraction/HighEnergy.lean','problems/05-partition-parity-dyadic/lean/Mismatch.lean']:
    print('\n-- '+name)
    for line in (repo/name).read_text().splitlines():
        if not line.startswith('import '):
            print(line)
print('''#print ParkinShanks.Balanced
#print ParkinShanks.DyadicEnergy
#check ParkinShanks.spike
#check ParkinShanks.criterion
#print axioms ParkinShanks.criterion
#check Ordinary.parity_scale
#print ParkinShanks.SmallExcess
#check ParkinShanks.scale_criterion
#check ParkinShanks.high_iff
#check ParkinShanks.quadratic_suffices
#print axioms Ordinary.parity_scale
#print axioms ParkinShanks.scale_criterion
#print axioms ParkinShanks.high_iff
#print axioms ParkinShanks.quadratic_suffices
#print ParkinShanks.mass
#check ParkinShanks.omitted_inverse
#check ParkinShanks.mass_identity
#check ParkinShanks.quadratic_iff
#check ParkinShanks.envelope
#print axioms ParkinShanks.envelope
#print axioms ParkinShanks.quadratic_iff''')
