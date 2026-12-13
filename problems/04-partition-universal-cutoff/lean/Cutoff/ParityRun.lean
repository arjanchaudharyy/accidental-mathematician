import Std

namespace PartitionBits

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

-- Dilate via bit permutations, from wide groups to single bits.
def scatter (w x : Nat) : Nat → Nat
| 0 => x
| s+1 =>
  let j := 1 <<< s
  let mask := ((1 <<< (4*w))-1) / ((1 <<< (4*j))-1) * ((1 <<< j)-1)
  scatter w ((x ||| (x <<< (3*j))) &&& mask) s

def tri (j : Nat) := j*(j+1)/2
def series (bits : Nat) : Nat → Nat
| 0 => bits
| j+1 => series bits j ^^^ (bits >>> tri (j+1))

-- Bit 4^s - 1 - i stores the parity at i. Right shifts truncate automatically.
def small : Nat → Nat
| 0 => 1
| s+1 =>
  let w := 1 <<< (2*s)
  let v := scatter w (small s) (2*s)
  series (v <<< 3) (3 <<< s)

-- Trim the unused low bits of the last, reversed table before convolution.
-- Its largest requested index is floor(14318288/4) = 3579572.
def trimmed := series ((scatter 1048576 (small 10) 20 <<< 3) >>> 614731) 2676

-- For one coefficient of P(q) = E(q)^3 P(q^4), only j with T_j = n mod 4 contribute.
def dot (bits n : Nat) : Nat → Nat
| 0 => if n%4 == 0 then ((bits >>> (3579572-n/4)) &&& 1) else 0
| j+1 => dot bits n j ^^^
    (if tri (j+1) ≤ n ∧ (n-tri (j+1))%4 = 0 then
       (bits >>> (3579572-(n-tri (j+1))/4)) &&& 1 else 0)

def run (bits : Nat) : Nat → Bool
| 0 => true
| i+1 => (dot bits (1434818*i+1404926) 5352 == 0) && run bits i

def ok (bits : Nat) := run bits 9 && (dot bits 14318288 5352 == 1)

theorem computed : ok trimmed = true := by decide +kernel
end PartitionBits
