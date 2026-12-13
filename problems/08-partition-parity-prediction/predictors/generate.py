"""Generate a Lean certificate using Jacobi, verify it with the Euler product."""
import sys

def parity(n):
    if n==1:
        return 1
    child=parity((n+3)//4)
    spread=int('000'.join(bin(child)[2:]),2)
    ans=k=t=0
    while t<n:
        ans ^= spread << t
        k+=1
        t+=k
    return ans & ((1<<n)-1)

n=int(sys.argv[1])
if n<1:
    raise ValueError(n)
w=int(format(parity(n),f'0{n}b')[::-1],2)
print(f'''import Prediction.BitFilter
namespace PartitionFilter.Example
set_option maxRecDepth {max(8192,2*n)}
set_option maxHeartbeats 40000000
set_option exponentiation.threshold {max(4096,2*n)}

def word : Nat := {hex(w)}

theorem valid : Certified {n} word := by
  unfold Certified
  decide +kernel

theorem all_bits : ∀ i < {n}, (bit {n} word i).toNat = Ordinary.p i % 2 :=
  lookup valid

theorem all_filters (i : Nat) (hi : i < {n}) (js : List Nat) :
    (bit {n} (taps word js) i).toNat = delayed i js % 2 :=
  filtered valid i hi js

end PartitionFilter.Example''')
