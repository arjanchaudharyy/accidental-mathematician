import ParkinShanks.Omit

namespace ParkinShanks

/-- Six times the sum of the first n squares. -/
def Q6 (n : Nat) := 2*n^3 + 3*n^2 + n

theorem Q6_next (n : Nat) : Q6 (n+1) = Q6 n + 6*(n+1)^2 := by
  unfold Q6
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.mul_add,Nat.add_mul,Nat.one_mul]
  omega

theorem Q6_mono {x y : Nat} (h : x ≤ y) : Q6 x ≤ Q6 y := by
  have := Nat.pow_le_pow_left h 3
  have := Nat.pow_le_pow_left h 2
  unfold Q6
  omega

theorem prefix_min (n : Nat) : Q6 (discrepancy n) ≤ 6*energy n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [energy,Nat.mul_add]
    by_cases h : discrepancy (n+1) ≤ discrepancy n
    · have := Q6_mono h
      omega
    · have w := step n
      rw [show discrepancy (n+1)=discrepancy n+1 by omega,Q6_next]
      omega

theorem traverse (n t : Nat) : discrepancy (n+t) ≤ discrepancy n+t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have h := step (n+t)
    rw [← Nat.add_assoc]; omega

theorem tail_max (n t : Nat) :
    6*energy (n+t) + Q6 (discrepancy n) ≤
    6*energy n + Q6 (discrepancy n+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have a := Nat.pow_le_pow_left (traverse n (t+1)) 2
    rw [← Nat.add_assoc n,← Nat.add_assoc (discrepancy n),Q6_next]
    rw [show energy (n+t+1) = energy (n+t) + discrepancy (n+t+1)^2 from rfl]
    rw [← Nat.add_assoc,← Nat.add_assoc (discrepancy n)] at a
    omega

/-- An unconditional growth bound. If the initial discrepancy is d,
    the least possible energy paid to reach it is the sum of d squares. -/
theorem envelope (n : Nat) :
    6*energy (2*n) + 4*Q6 (discrepancy n) ≤
    24*energy n + Q6 (discrepancy n+n) := by
  have a := tail_max n n
  have b := prefix_min n
  rw [Nat.two_mul]
  omega

end ParkinShanks
