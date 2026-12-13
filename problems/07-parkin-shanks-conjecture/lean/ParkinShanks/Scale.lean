import ParkinShanks.Frobenius
import ParkinShanks.ParkinShanks

namespace ParkinShanks

/-- Compute the next block using only p(0),...,p(N-1) for t ≤ 2N.
    Truncation makes the dependence on the first block explicit. -/
def firstBlock (N : Nat) : Ordinary.Series :=
  fun i => if i < N then Ordinary.P i else 0

def liftBit (N i : Nat) : Nat :=
  (Ordinary.euler (2*N) (Ordinary.dilate (firstBlock N)) i % 2).toNat

def liftCount (N : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => liftCount N t + liftBit N t

def liftEnergy (N : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => liftEnergy N t + (2 * (liftCount N (t+1) : Int) - (t+1 : Nat)).natAbs ^ 2

theorem lift_bit (N i : Nat) (hi : i < 2*N) : liftBit N i = Ordinary.p i % 2 := by
  have e : ∀ k ≤ i, Ordinary.dilate (firstBlock N) k = Ordinary.dilate Ordinary.P k := by
    intro k hk
    simp only [Ordinary.dilate,firstBlock,if_pos (show k/2 < N by omega)]
  unfold liftBit
  rw [Ordinary.local_euler (2*N) i e,Ordinary.parity_scale _ _ (by omega)]
  unfold Ordinary.P
  omega

theorem lift_count (N t : Nat) (ht : t ≤ 2*N) : liftCount N t = odds t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [liftCount,odds,ih (by omega),lift_bit N t (by omega)]

theorem lift_energy (N t : Nat) (ht : t ≤ 2*N) : liftEnergy N t = energy t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [liftEnergy,energy,ih (by omega),lift_count N (t+1) ht]
    rfl

/-- The remaining estimate. It permits upward fluctuations. -/
def SmallExcess : Prop :=
  ∀ k : Nat, 0 < k → ∃ J : Nat, ∀ j ≥ J,
    let N := 2^j
    k * liftEnergy N (2*N) ≤ 4 * (k * energy N) + N^3

private theorem extend (k J : Nat)
    (h : ∀ j ≥ J, k * energy (2*2^j) ≤ 4 * (k * energy (2^j)) + (2^j)^3)
    (j : Nat) (hj : j ≥ J) :
    k * energy (2^j) ≤ (2^j)^3 + k * energy (2^J) * (2^j)^2 := by
  induction j with
  | zero =>
    have : J = 0 := by omega
    subst J
    simp
  | succ j ih =>
    by_cases e : J=j+1
    · subst J
      have p : 1 ≤ (2^(j+1))^2 := Nat.pow_pos (Nat.pow_pos (by decide))
      have := Nat.mul_le_mul_left (k * energy (2^(j+1))) p
      rw [Nat.mul_one] at this
      omega
    have y := h j (by omega)
    have z := ih (by omega)
    rw [Nat.pow_succ, Nat.mul_comm (2^j) 2, Nat.mul_pow, Nat.mul_pow,
        Nat.mul_left_comm (k*energy (2^J)) (2^2)]
    omega

theorem balance_of_excess (h : SmallExcess) : Balanced := by
  apply of_energy
  intro k hk
  obtain ⟨J,t⟩ := h (2*k) (by omega)
  simp only [lift_energy _ _ (Nat.le_refl _)] at t
  refine ⟨J+2*k*energy (2^J),?_⟩
  intro j hj
  have y := extend (2*k) J t j (by omega)
  have lt : j < 2^j := Nat.lt_two_pow_self
  have d := Nat.mul_lt_mul_of_pos_right (show 2*k*energy (2^J) < 2^j by omega)
    (show 0 < (2^j)^2 from Nat.pow_pos (Nat.pow_pos (by decide)))
  rw [Nat.mul_comm (2^j) ((2^j)^2),← Nat.pow_succ] at d
  change 2*k*energy (2^J) * (2^j)^2 < (2^j)^3 at d
  rw [Nat.mul_assoc 2 k (energy (2^j))] at y
  omega

theorem excess_of_balance (h : Balanced) : SmallExcess := by
  intro k hk
  obtain ⟨J,t⟩ := to_energy h (8*k) (by omega)
  refine ⟨J,?_⟩
  intro j hj
  have w := t (j+1) (by omega)
  rw [Nat.pow_succ,Nat.mul_comm (2^j) 2,Nat.mul_pow,Nat.mul_assoc] at w
  dsimp only
  rw [lift_energy _ _ (Nat.le_refl _)]
  omega

theorem scale_criterion : Balanced ↔ SmallExcess :=
  ⟨excess_of_balance,balance_of_excess⟩

/-- A uniform quadratic bound would suffice. It has not been established. -/
theorem quadratic_suffices (C J : Nat)
    (h : ∀ j ≥ J, let N := 2^j
                  liftEnergy N (2*N) ≤ 4 * energy N + C * N^2) : Balanced := by
  apply balance_of_excess
  intro k hk
  refine ⟨J + k*C,?_⟩
  intro j hj
  have a := Nat.mul_le_mul_left k (h j (by omega))
  have lt : j < 2^j := Nat.lt_two_pow_self
  have b := Nat.mul_le_mul_right ((2^j)^2) (show k*C ≤ 2^j by omega)
  rw [Nat.mul_comm (2^j) ((2^j)^2),← Nat.pow_succ] at b
  change k*C * (2^j)^2 ≤ (2^j)^3 at b
  dsimp only at a ⊢
  rw [Nat.mul_add,Nat.mul_left_comm k 4, ← Nat.mul_assoc k C] at a
  omega
end ParkinShanks
