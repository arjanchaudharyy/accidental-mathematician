import ParkinShanks.ParkinShanks

namespace ParkinShanks

def highCriterion : Prop :=
  ∀ k : Nat, 0 < k → ∃ J : Nat, ∀ j ≥ J,
    k * energy (2^(j+1)) < (2^(j+1))^3 ∨
    energy (2^(j+1)) ≤ 4 * energy (2^j)

private theorem cubic (i : Nat) : (2^(i+1))^3 = 8 * (2^i)^3 := by
  rw [Nat.pow_succ 2 i, Nat.mul_pow, Nat.mul_comm]

private theorem double (k x y : Nat) (le : x ≤ 4*y) : k*x ≤ 4*(k*y) := by
  have h := Nat.mul_le_mul_left k le
  rwa [Nat.mul_left_comm k 4] at h

/-- A high endpoint requires a backward chain whose normalized energies double at
    every step. The natural-number inequality uses no division. -/
theorem backward (k J : Nat)
    (drift : ∀ j ≥ J, k * energy (2^(j+1)) < (2^(j+1))^3 ∨
        energy (2^(j+1)) ≤ 4 * energy (2^j))
    (t : Nat) (high : (2^(J+t))^3 ≤ k * energy (2^(J+t))) :
    2^t * (2^J)^3 ≤ k * energy (2^J) := by
  suffices aux : ∀ m : Nat, 2^m * (2^(J+t))^3 ≤ k * energy (2^(J+t)) →
      2^(m+t) * (2^J)^3 ≤ k * energy (2^J) by
    simpa using aux 0 (by simpa)
  clear high
  induction t with
  | zero => intro m h; exact h
  | succ t ih =>
    intro m h
    rw [← Nat.add_assoc] at h
    have hpos : 1 ≤ 2^m := Nat.pow_pos (by decide)
    have top := Nat.mul_le_mul_right ((2^(J+t+1))^3) hpos
    rcases drift (J+t) (by omega) with small|le
    · rw [Nat.one_mul] at top; omega
    have w := double k _ _ le
    rw [Nat.add_succ, ← Nat.succ_add]
    apply ih (m+1)
    rw [cubic, Nat.mul_left_comm (2^m) 8] at h
    rw [Nat.pow_succ 2 m, Nat.mul_comm (2^m) 2, Nat.mul_assoc]
    omega

theorem high_iff : Balanced ↔ highCriterion := by
  rw [criterion]
  constructor
  · intro h k hk
    obtain ⟨J,w⟩ := h k hk
    exact ⟨J,fun j hj => Or.inl (w (j+1) (by omega))⟩
  · intro h k hk
    obtain ⟨J,drift⟩ := h k hk
    refine ⟨J+k*energy (2^J),?_⟩
    intro j hj
    let t := j-J
    have hlt : t < 2^t := Nat.lt_two_pow_self
    have hp : 1 ≤ (2^J)^3 := Nat.pow_pos (Nat.pow_pos (by decide))
    have hw := Nat.mul_le_mul_left (2^t) hp
    rw [Nat.mul_one] at hw
    by_cases good : k * energy (2^j) < (2^j)^3
    · exact good
    have e : J+t = j := by unfold t; omega
    have v := backward k J drift t (by rw [e]; omega)
    omega

/-- A uniform quadratic additive error would be sufficient. -/
theorem of_forcing (C J : Nat)
    (h : ∀ j ≥ J, energy (2^(j+1)) ≤ 3 * energy (2^j) + C*(2^j)^2) :
    Balanced := by
  apply high_iff.mpr
  intro k hk
  refine ⟨J+k*C,?_⟩
  intro j hj
  have t := h j (by omega)
  by_cases w : energy (2^(j+1)) ≤ 4 * energy (2^j)
  · exact Or.inr w
  have u : energy (2^(j+1)) < 4*(C*(2^j)^2) := by omega
  have lt : j < 2^j := Nat.lt_two_pow_self
  have b := Nat.mul_le_mul_right ((2^j)^2) (show k*C ≤ 2^j by omega)
  rw [Nat.mul_assoc, Nat.mul_comm (2^j) ((2^j)^2), ← Nat.pow_succ] at b
  change k * (C*(2^j)^2) ≤ (2^j)^3 at b
  have v := Nat.mul_lt_mul_of_pos_left u hk
  rw [Nat.mul_left_comm k 4] at v
  left
  rw [cubic]
  omega

#print axioms of_forcing
#print axioms backward
#print axioms high_iff
end ParkinShanks
