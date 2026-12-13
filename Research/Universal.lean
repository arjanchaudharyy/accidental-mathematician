import Std

namespace Universal
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def Cutoff (p : Nat → Nat) (K : Nat) : Prop :=
  ∀ m r : Nat, 2 ≤ m → r < m →
    (∀ k < K, p (m*k+r) % m = 0) → ∀ k, p (m*k+r) % m = 0

def width := 816
def modulus := (1 : Nat) <<< (width*47725)
def digit (x n : Nat) := (x >>> (width*n)) % (1 <<< width)

-- Euler polynomial in base B = 2^816. Group the signs in pairs.
def term (j : Nat) :=
  let t := (1 : Nat) <<< (width*(j*(3*j-1)/2))
  t + (t <<< (width*j))

def euler : Nat → Nat
  | 0 => 1
  | i+1 => (euler i + term (2*i+2)) - term (2*i+1)

-- A candidate inverse. Correctness for this instance is checked by multiplication.
def liftInv (e : Nat) : Nat → Nat
  | 0 => 1
  | i+1 =>
    let b := (1 : Nat) <<< (min (1 <<< (i+1)) (width*47725))
    let y := liftInv e i
    y * (b+2-(e%b*y)%b) % b

def firstTerms (x : Nat) : Nat → Bool
  | 0 => true
  | k+1 => (digit x (5390*k+4604) % 5390 == 0) && firstTerms x k

def check (x : Nat) : Bool :=
  ((euler 89 * x) % modulus == 1) && (x < modulus) &&
    firstTerms x 8 && (digit x 47724 % 5390 == 2695)

theorem certificate : ∃ x, check x = true :=
  ⟨liftInv (euler 89) 26, by decide +kernel⟩

end Universal
