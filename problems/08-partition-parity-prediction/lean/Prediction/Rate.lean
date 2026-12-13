import Std

namespace PartitionFilter

/-- Remove the fourth-root error term from the prime-cover estimate. -/
theorem rate (t W V C : Nat) (ht : 0 < t) (h : t ≤ 2*W*W + W*V)
    (hv : V^4 ≤ C*((2*t)*(2*t))) : t ≤ (4*C+8)*W^2 := by
  apply Classical.byContradiction
  intro ne
  have a : 4*(W*W)*(C+2) < t := by
    rw [show 4*(W*W)*(C+2)=(4*C+8)*W^2 by
      rw [Nat.pow_two, show 4*C+8=4*(C+2) by omega]; ac_rfl]
    omega
  have a' : 4*(W*W)<t := Nat.lt_of_le_of_lt
    (Nat.le_mul_of_pos_right _ (by omega)) a
  rw [Nat.mul_assoc 2 W W] at h
  have b : t ≤ 2*(W*V) := by omega
  have c : t*t ≤ (4*(W*W))*(V*V) := by
    apply Nat.le_trans (Nat.mul_le_mul b b)
    exact Nat.le_of_eq (by rw [show 4=2*2 by decide]; ac_rfl)
  have d : (C+2)*t < V*V := by
    apply Classical.byContradiction
    intro e
    have h1 := Nat.mul_le_mul_left (4*(W*W)) (show V*V ≤ (C+2)*t by omega)
    have h2 := Nat.mul_lt_mul_of_pos_right a ht
    rw [Nat.mul_assoc (4*(W*W))] at h2
    omega
  have lt := Nat.mul_lt_mul_of_pos_right d (show 0<V*V by omega)
  have le := Nat.mul_le_mul_left ((C+2)*t) (Nat.le_of_lt d)
  have lhs := Nat.lt_of_le_of_lt le lt
  rw [show (C+2)*t*((C+2)*t)=((C+2)*(C+2))*(t*t) by ac_rfl,
      show V*V*(V*V)=V^4 by simp [Nat.pow_succ,Nat.mul_assoc]] at lhs
  rw [show C*((2*t)*(2*t))=(4*C)*(t*t) by rw [show 4=2*2 by decide]; ac_rfl] at hv
  have lower : 4*C ≤ (C+2)*(C+2) := by
    simp only [Nat.add_mul,Nat.mul_add]; omega
  have := Nat.mul_le_mul_right (t*t) lower
  omega

end PartitionFilter
