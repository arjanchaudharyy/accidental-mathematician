import Std

namespace Mismatch

/-- 4/9 and a rational with power-of-two denominator have different numerators
    when cleared to denominator 9 * 2^b. -/
theorem gap (b z : Nat) : 4*2^b ≠ 9*z := by
  have t : 2^b%3=1 ∨ 2^b%3=2 := by
    induction b with
    | zero => decide
    | succ b ih => rw [Nat.pow_succ]; omega
  omega

/-- Rows are counts for two events in one common finite sample.
    The two margins differ by the signed difference of the mismatches.
    If both margins are within 1/(27 * 2^b) of their limits, a positive
    fraction must disagree. No independence between events is used. -/
theorem lower (b z n x y both left right : Nat)
    (hx : x = both + left) (hy : y = both + right)
    (ax : 3*2^b*(9*x) ≤ 3*2^b*(4*n)+n)
    (bx : 3*2^b*(4*n) ≤ 3*2^b*(9*x)+n)
    (ay : 27*(2^b*y) ≤ 27*(z*n)+n)
    (by' : 27*(z*n) ≤ 27*(2^b*y)+n) :
    n ≤ 27*(2^b*(left+right)) := by
  have g := gap b z
  rw [hx] at ax bx
  rw [hy] at ay by'
  rcases Nat.lt_or_gt_of_ne g with h|h
  · have e := Nat.mul_le_mul_right n h
    rw [Nat.succ_mul] at e
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm (2^b) 9,
      Nat.mul_left_comm (2^b) 4] at ax bx ay by' e ⊢
    omega
  · have e := Nat.mul_le_mul_right n h
    rw [Nat.succ_mul] at e
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm (2^b) 9,
      Nat.mul_left_comm (2^b) 4] at ax bx ay by' e ⊢
    omega

#print axioms gap
#print axioms lower
end Mismatch
