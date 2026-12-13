import Cutoff.EulerBridge

namespace Ordinary

/-- Insert a zero after each coefficient, i.e. substitute q². -/
def dilate (f : Series) : Series :=
  fun n => if n%2 = 0 then f (n/2) else 0

theorem shift_mul (j k : Nat) (f : Series) :
    strip j (strip k f) = strip k (strip j f) := by
  funext n
  unfold strip
  rw [Nat.sub_sub,Nat.sub_sub,Nat.add_comm j k]
  repeat' first | omega | split

private theorem commute (j b : Nat) (f : Series) :
    strip j (euler b f) = euler b (strip j f) := by
  induction b generalizing f with
  | zero => rfl
  | succ b ih => rw [euler,euler,ih,shift_mul]

private theorem respect (b : Nat) (f g : Series) (h : ∀ i, f i % 2 = g i % 2) :
    ∀ i, euler b f i % 2 = euler b g i % 2 := by
  induction b generalizing f g with
  | zero => exact h
  | succ b ih =>
    rw [euler,euler]
    apply ih
    intro i
    have := h i
    have := h (i-(b+1))
    unfold strip
    split <;> omega

private theorem twice (j : Nat) (f : Series) (i : Nat) :
    strip j (strip j (dilate f)) i % 2 = dilate (strip j f) i % 2 := by
  unfold strip dilate
  rw [Nat.sub_sub]
  by_cases hi : i%2=0
  · rw [if_pos hi,if_pos hi]
    have e : (i-(j+j))/2 = i/2-j := by omega
    rw [e]
    dsimp only
    repeat' first | omega | split
  · repeat' first | omega | split

/-- Frobenius for a truncated Euler product acting on a dilated series. -/
theorem square_action (b : Nat) (f : Series) :
    ∀ i, euler b (euler b (dilate f)) i % 2 = dilate (euler b f) i % 2 := by
  induction b generalizing f with
  | zero => intro i; rfl
  | succ b ih =>
    intro i
    rw [euler,euler,euler,commute]
    exact (respect b _ _ (respect b _ _ (twice (b+1) f)) i).trans (ih _ i)

private theorem mod_diagonal (b n : Nat) (f g : Series)
    (h : ∀ k < n, f k % 2 = g k % 2) :
    (euler b f n - euler b g n)%2 = (f n - g n)%2 := by
  induction b generalizing f g with
  | zero => rfl
  | succ b ih =>
    have h' : ∀ k < n, strip (b+1) f k % 2 = strip (b+1) g k % 2 := by
      intro k hk
      have k1 := h k hk
      have k2 := h (k-(b+1)) (by omega)
      unfold strip
      split <;> omega
    rw [euler,euler,ih _ _ h']
    unfold strip
    split
    · have w := h (n-(b+1)) (by omega)
      omega
    · omega

abbrev P : Series := fun n => (p n : Int)

/-- P(q) ≡ E_b(q) P(q²) through degree b. -/
theorem parity_scale (b n : Nat) (hn : n ≤ b) :
    euler b (dilate P) n % 2 = P n % 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have d := mod_diagonal b n (euler b (dilate P)) P
      (fun k h => ih k h (by omega))
    have eq := square_action b P n
    conv at eq => rhs; unfold dilate
    have t : euler b P (n/2) = if n/2 = 0 then 1 else 0 :=
      partition_inverse _ _ (by omega)
    rw [t] at eq
    have s : euler b P n = if n = 0 then 1 else 0 := partition_inverse _ _ hn
    rw [s] at d
    by_cases hn0 : n = 0
    · subst n; simp at d eq; omega
    · have z : (if n%2 = 0 then (if n/2 = 0 then (1 : Int) else 0) else 0) = 0 := by
        split <;> first | rfl | (split <;> omega)
      rw [z] at eq
      rw [if_neg hn0] at d
      omega

end Ordinary
