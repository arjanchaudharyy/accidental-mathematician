import ParkinShanks.Scale

namespace ParkinShanks
open Ordinary

/-- Product of all Euler factors through b except the one at h. -/
def skipEuler (h : Nat) : Nat → Series → Series
  | 0, f => f
  | b+1, f => skipEuler h b (if b+1=h then f else strip (b+1) f)

private theorem below (h b : Nat) (lt : b < h) (f : Series) :
    skipEuler h b f = euler b f := by
  induction b generalizing f with
  | zero => rfl
  | succ b ih => rw [skipEuler, if_neg (by omega), ih (by omega), euler]

theorem insert_factor (h b : Nat) (pos : 0 < h) (le : h ≤ b) (f : Series) :
    skipEuler h b (strip h f) = euler b f := by
  induction b generalizing f with
  | zero => omega
  | succ b ih =>
    by_cases he : b+1=h
    · subst h
      rw [skipEuler,if_pos rfl,below _ _ (by omega),euler]
    · rw [skipEuler,if_neg he,shift_mul,ih (by omega),euler]

/-- Reciprocal-product characterization for partitions omitting size h. -/
theorem omitted_inverse (h b n : Nat) (pos : 0 < h) (le : h ≤ b) (hn : n ≤ b) :
    skipEuler h b (strip h P) n = if n=0 then 1 else 0 := by
  rw [insert_factor h b pos le]
  exact partition_inverse b n hn

/-- For each i < j count whether the coefficient omitting size j-i is odd. -/
def row (j : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => row j i + (strip (j-i) P j % 2).toNat

def pairs : Nat → Nat
  | 0 => 0
  | j+1 => pairs j + row j j

def mass : Nat → Nat
  | 0 => 0
  | n+1 => mass n + pairs (n+1)

theorem odds_le (n : Nat) : odds n ≤ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [odds]; omega

theorem row_identity (j i : Nat) (le : i ≤ j) :
    row j i = if p j % 2 = 0 then odds i else i - odds i := by
  induction i with
  | zero => simp [row,odds]
  | succ i ih =>
    have w := odds_le i
    rw [row,ih (by omega),odds]
    unfold strip P
    rw [if_pos (show j-i ≤ j by omega),show j-(j-i)=i by omega]
    by_cases hj : p j % 2 = 0 <;> simp only [hj, ↓reduceIte] <;> omega

theorem pair_count (n : Nat) : pairs n = odds n * (n - odds n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have w := odds_le n
    rw [pairs,ih,row_identity n n (by omega),odds]
    split
    · rw [show p n % 2 = 0 by assumption,Nat.add_zero,
          show n+1-odds n=n-odds n+1 by omega,Nat.mul_succ]
    · rw [show p n % 2 = 1 by omega,show n+1-(odds n+1)=n-odds n by omega,Nat.succ_mul]

private theorem squares (x y : Nat) :
    ((x : Int) - y).natAbs^2 + 4*(x*y) = (x+y)^2 := by
  have aux (a b : Nat) (h : b ≤ a) :
      (a-b)^2 + 4*(a*b) = (a+b)^2 := by
    generalize z : a-b = t
    rw [show a=t+b by omega]
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_comm b t]
    omega
  rcases Nat.le_total x y with w|w
  · rw [show ((x : Int)-y).natAbs = y-x by omega,Nat.mul_comm x y,Nat.add_comm x y]
    exact aux y x w
  · rw [show ((x : Int)-y).natAbs = x-y by omega]
    exact aux x y w

theorem one_prefix (n : Nat) : discrepancy n ^ 2 + 4 * pairs n = n^2 := by
  have h := odds_le n
  have t := squares (odds n) (n-odds n)
  rw [show odds n + (n-odds n) = n by omega,
    show (odds n : Int) - ↑(n-odds n) = 2*(odds n : Int) - n by omega] at t
  rw [pair_count]
  exact t

theorem mass_identity (n : Nat) :
    6 * energy n + 24 * mass n = 2*n^3 + 3*n^2 + n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have t := one_prefix (n+1)
    rw [energy,mass]
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.mul_add,Nat.add_mul,Nat.one_mul] at ih t ⊢
    omega

theorem quadratic_iff (n C : Nat) :
    energy (2*n) ≤ 4*energy n+C*n^2 ↔
    4*n^3+48*mass n ≤ 12*mass (2*n)+n+3*(C*n^2) := by
  have a := mass_identity n
  have b := mass_identity (2*n)
  rw [Nat.mul_pow,Nat.mul_pow] at b
  omega

theorem omission_suffices (C J : Nat)
    (h : ∀ j ≥ J, let n := 2^j
                  4*n^3+48*mass n ≤ 12*mass (2*n)+n+3*(C*n^2)) :
    Balanced := by
  apply quadratic_suffices C J
  intro j hj
  dsimp only
  rw [lift_energy _ _ (Nat.le_refl _)]
  exact (quadratic_iff _ _).mpr (h j hj)

end ParkinShanks
