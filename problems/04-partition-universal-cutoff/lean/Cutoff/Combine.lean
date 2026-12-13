import Std

namespace DelayProof

-- A unit modulo 5 can be cancelled, checked on its four possible residues.
private theorem cancel5 {d t : Nat} (hd : d % 5 ≠ 0) :
    (d * t) % 5 = 0 ↔ t % 5 = 0 := by
  rw [Nat.mul_mod]
  have u : d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by omega
  rcases u with u | u | u | u <;> rw [u] <;> omega

theorem combine {d v n : Nat} (hd : d % 5 ≠ 0) (hv : d ∣ v) (h : 5^n ∣ v) :
    5^n * d ∣ v := by
  induction n generalizing v with
  | zero => simpa using hv
  | succ n ih =>
    obtain ⟨t, rfl⟩ := hv
    rw [Nat.pow_succ, Nat.mul_comm (5^n)] at h
    have ht : 5 ∣ t := by
      have h5 := Nat.dvd_trans (Nat.dvd_mul_right 5 (5^n)) h
      exact Nat.dvd_of_mod_eq_zero ((cancel5 hd).mp (Nat.mod_eq_zero_of_dvd h5))
    obtain ⟨w, rfl⟩ := ht
    rw [Nat.mul_left_comm d] at h
    have hw := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5) h
    rw [Nat.pow_succ, Nat.mul_comm (5^n) 5, Nat.mul_assoc, Nat.mul_left_comm d]
    exact Nat.mul_dvd_mul_left 5 (ih (Nat.dvd_mul_right d w) hw)

theorem scaled_zero {a z : Nat} :
    ((5^a * (3^(a-1)*z)) % 5^(a+1) = 0) ↔ z % 5 = 0 := by
  have hu : ∀ n : Nat, (3^n) % 5 ≠ 0 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_comm]
      exact fun h => ih ((cancel5 (by decide : 3 % 5 ≠ 0)).mp h)
  rw [Nat.pow_succ, ← Nat.dvd_iff_mod_eq_zero]
  exact Iff.trans ⟨Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0 < 5)),
    Nat.mul_dvd_mul_left (5^a)⟩ (Nat.dvd_iff_mod_eq_zero.trans (cancel5 (hu _)))

end DelayProof
