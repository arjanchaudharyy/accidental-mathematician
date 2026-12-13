import Cutoff.Ordinary

namespace ParkinShanks

/-- Count odd partition numbers over 0 ≤ i < n. -/
def odds : Nat → Nat
  | 0 => 0
  | n+1 => odds n + Ordinary.p n % 2

def discrepancy (n : Nat) : Nat :=
  (2 * (odds n : Int) - n).natAbs

/-- Exact epsilon definition, with reciprocal integer tolerances for twice
the distance of the odd proportion from one half. -/
def Balanced : Prop :=
  ∀ k : Nat, 0 < k → ∃ B : Nat, ∀ n ≥ B, k * discrepancy n < n

/-- Sum of squared discrepancies through endpoint n, inclusive. -/
def energy : Nat → Nat
  | 0 => 0
  | n+1 => energy n + discrepancy (n+1)^2

def DyadicEnergy : Prop :=
  ∀ k : Nat, 0 < k → ∃ J : Nat, ∀ j ≥ J, k * energy (2^j) < (2^j)^3

theorem step (n : Nat) : discrepancy (n+1) ≤ discrepancy n + 1 := by
  unfold discrepancy
  rw [odds]
  omega

private theorem cube_step (x y : Nat) (h : x ≤ y+1) : x^3 ≤ y^3 + 3*x^2 := by
  by_cases w : x ≤ y
  · exact Nat.le_trans (Nat.pow_le_pow_left w 3) (Nat.le_add_right _ _)
  rw [show x = y+1 by omega]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.mul_add,Nat.add_mul,Nat.one_mul]
  omega

/-- A large bias forces a large accumulated energy. -/
theorem spike (n : Nat) : discrepancy n ^ 3 ≤ 3 * energy n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have := cube_step _ _ (step n)
    rw [energy,Nat.mul_add]
    omega

theorem monotone {m n : Nat} (h : m ≤ n) : energy m ≤ energy n := by
  induction n with
  | zero => rw [show m = 0 by omega]; omega
  | succ n ih =>
    by_cases e : m = n+1
    · exact Nat.le_of_eq (congrArg energy e)
    exact Nat.le_trans (ih (by omega)) (by rw [energy]; omega)

private theorem cover (n : Nat) (h : 0 < n) : ∃ j : Nat, n ≤ 2^j ∧ 2^j < 2*n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n=0
    · exact ⟨0,by omega,by omega⟩
    obtain ⟨j,a,b⟩ := ih (by omega)
    by_cases c : n+1 ≤ 2^j
    · exact ⟨j,c,by omega⟩
    exact ⟨j+1,by rw [Nat.pow_succ]; omega,by rw [Nat.pow_succ]; omega⟩

theorem of_energy (h : DyadicEnergy) : Balanced := by
  intro k hk
  obtain ⟨J,t⟩ := h (24*k^3) (by exact Nat.mul_pos (by decide) (Nat.pow_pos hk))
  refine ⟨2^J,?_⟩
  intro n hn
  obtain ⟨j,a,b⟩ := cover n (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn)
  have le : J ≤ j := by
    apply Classical.byContradiction
    intro e
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ J by omega)
    rw [Nat.pow_succ] at this
    have : 0 < 2^j := Nat.pow_pos (by decide)
    omega
  have x := Nat.mul_le_mul_left (k^3) (spike n)
  have y := Nat.mul_le_mul_left (24*k^3) (monotone a)
  have z := Nat.lt_trans (t j le) (Nat.pow_lt_pow_left b (by decide : 3 ≠ 0))
  rw [Nat.mul_pow 2 n] at z
  rw [Nat.mul_comm 3,← Nat.mul_assoc,Nat.mul_comm (k^3) (energy n),Nat.mul_comm (energy n) (k^3)] at x
  simp only [Nat.mul_assoc] at y z
  have g : (k * discrepancy n)^3 < n^3 := by
    rw [Nat.mul_pow]; omega
  exact Nat.lt_of_not_ge (fun w => Nat.not_le_of_gt g (Nat.pow_le_pow_left w 3))

private theorem sum_bound (k B : Nat) (pos : 0 < k)
    (h : ∀ n ≥ B, k * discrepancy n < n) (n : Nat) (hn : B ≤ n) :
    k * energy n ≤ k * energy B + n^3 := by
  induction n with
  | zero => rw [show B = 0 by omega]; omega
  | succ n ih =>
    by_cases e : B = n+1
    · subst B; omega
    have t := h (n+1) hn
    have w := Nat.mul_le_mul (Nat.le_of_lt t) (show discrepancy (n+1) ≤ n+1 by
      have d := step n
      have u := h n (by omega)
      have v : 1 ≤ k := pos
      have := Nat.mul_le_mul_right (discrepancy n) v
      omega)
    rw [Nat.mul_assoc,← Nat.pow_two,← Nat.pow_two] at w
    have inc : n^3+(n+1)^2 ≤ (n+1)^3 := by
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.mul_add,Nat.add_mul,Nat.one_mul]
      omega
    have := ih (by omega)
    rw [energy,Nat.mul_add]
    omega

theorem to_energy (h : Balanced) : DyadicEnergy := by
  intro k hk
  have pos : 0 < 2*k := by omega
  obtain ⟨B,t⟩ := h (2*k) pos
  refine ⟨B+2*k*energy B,?_⟩
  intro j hj
  have lt : j < 2^j := Nat.lt_two_pow_self
  have y := sum_bound (2*k) B pos t (2^j) (by omega)
  rw [Nat.mul_assoc,Nat.mul_assoc] at y
  have big := Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^j) (by decide : 1 ≤ 3)
  rw [Nat.pow_one] at big
  rw [Nat.mul_assoc] at hj
  omega

theorem criterion : Balanced ↔ DyadicEnergy := ⟨to_energy,of_energy⟩

end ParkinShanks
