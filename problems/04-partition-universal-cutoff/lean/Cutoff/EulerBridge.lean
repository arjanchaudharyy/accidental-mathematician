import Cutoff.Ordinary

namespace Ordinary

/-- Generating series represented by their integer coefficients. -/
abbrev Series := Nat → Int

def boundedSeries (b : Nat) : Series := fun n => (enumerate n b n).length

def strip (j : Nat) (f : Series) : Series :=
  fun n => f n - if j ≤ n then f (n-j) else 0

/-- Multiply by (1-X^b) down to (1-X) in descending order. -/
def euler : Nat → Series → Series
  | 0, f => f
  | b+1, f => euler b (strip (b+1) f)

private theorem fuel_invariant (n b t : Nat) (ht : n ≤ t) :
    enumerate t b n = enumerate n b n := by
  induction n using Nat.strongRecOn generalizing b t with
  | ind n ih =>
    cases n with
    | zero => cases t <;> simp [enumerate]
    | succ n =>
      cases t with
      | zero => omega
      | succ t =>
        simp only [enumerate, Nat.succ_ne_zero, ↓reduceIte]
        congr 1
        funext i
        rw [ih (n+1-(i+1)) (by omega) (i+1) t (by omega),
            ih (n+1-(i+1)) (by omega) (i+1) n (by omega)]

theorem strip_largest (b : Nat) :
    strip (b+1) (boundedSeries (b+1)) = boundedSeries b := by
  funext n
  unfold strip boundedSeries
  cases n with
  | zero => simp [enumerate]
  | succ n =>
    by_cases hb : b+1 ≤ n+1
    · rw [if_pos hb, enumerate]; conv => rhs; rw [enumerate]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.min_eq_left hb,
        Nat.min_eq_left (show b ≤ n+1 by omega), List.range_succ,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append, List.length_map]
      rw [fuel_invariant (n+1-(b+1)) (b+1) n (by omega)]
      omega
    · rw [if_neg hb, enumerate]; conv => rhs; rw [enumerate]
      simp only [Nat.min_eq_right (show n+1 ≤ b+1 by omega),
        Nat.min_eq_right (show n+1 ≤ b by omega), Int.sub_zero]

theorem finite_inverse (b : Nat) :
    euler b (boundedSeries b) = fun n => if n = 0 then 1 else 0 := by
  induction b with
  | zero =>
    funext n
    cases n <;> simp [euler,boundedSeries,enumerate]
  | succ b ih => rw [euler,strip_largest,ih]

theorem local_euler (b n : Nat) {f g : Series} (h : ∀ k ≤ n, f k = g k) :
    euler b f n = euler b g n := by
  induction b generalizing f g with
  | zero => exact h n (Nat.le_refl n)
  | succ b ih =>
    rw [euler,euler]
    apply ih
    intro k hk
    simp only [strip,h k hk,h (k-(b+1)) (by omega)]

/-- Euler's inverse product at every truncation deep enough for coefficient n. -/
theorem partition_inverse (b n : Nat) (hn : n ≤ b) :
    euler b (fun k => p k) n = if n = 0 then 1 else 0 := by
  have h : ∀ k ≤ n, (p k : Int) = boundedSeries b k := by
    intro k hk
    cases k with
    | zero => simp [p,partitions,enumerate,boundedSeries]
    | succ k =>
      unfold p partitions boundedSeries
      rw [enumerate]; conv => rhs; rw [enumerate]
      simp only [Nat.min_self,Nat.min_eq_right (show k+1 ≤ b by omega)]
  rw [local_euler b n h,finite_inverse]

def IsInverse (f : Series) : Prop :=
  ∀ n, euler n f n = if n = 0 then 1 else 0

theorem diagonal (n b : Nat) (f g : Series) (h : ∀ k < n, f k = g k) :
    euler b f n - euler b g n = f n - g n := by
  induction b generalizing f g with
  | zero => rfl
  | succ b ih =>
    have h' : ∀ k < n, strip (b+1) f k = strip (b+1) g k := by
      intro k hk
      simp only [strip,h k hk,h (k-(b+1)) (by omega)]
    rw [euler,euler,ih _ _ h']
    unfold strip
    split
    · rw [h (n-(b+1)) (by omega)]; omega
    · omega

/-- Any formal inverse from a q-series proof has the combinatorial coefficients. -/
theorem inverse_unique (f : Series) (h : IsInverse f) : f = fun n => (p n : Int) := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have d := diagonal n n f (fun i => p i) ih
    rw [h n, partition_inverse n n (Nat.le_refl n)] at d
    dsimp only at d
    omega

theorem spec (f : Series) : IsInverse f ↔ f = fun n => (p n : Int) := by
  refine ⟨inverse_unique f,?_⟩
  rintro rfl n
  exact partition_inverse n n (Nat.le_refl n)
end Ordinary
