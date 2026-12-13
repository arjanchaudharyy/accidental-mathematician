import Prediction.BitFilter

namespace PartitionFilter

/-- Mismatches below N on one class. Both inputs may be arbitrary natural lifts. -/
def errors (D a : Nat) (f g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => errors D a f g n +
      (if n%D=a ∧ f n%2 ≠ g n%2 then 1 else 0)

theorem mono (D a : Nat) (f g : Nat → Nat) {m n : Nat} (h : m ≤ n) :
    errors D a f g m ≤ errors D a f g n := by
  induction n with
  | zero => rw [show m=0 by omega]; exact Nat.le_refl _
  | succ n ih =>
    by_cases e : m=n+1
    · rw [e]; exact Nat.le_refl _
    · rw [errors]
      exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

def diff (f : Nat → Nat) (T i : Nat) :=
  f i + if T ≤ i then f (i-T) else 0

/-- Count the initial T boundary terms separately. -/
theorem periodic_bound (D a T : Nat) (f g : Nat → Nat)
    (hd : D ∣ T) (hg : ∀ i, g (i+T)%2 = g i%2) (n : Nat) :
    errors D a (diff f T) (fun _ => 0) n ≤
      T + errors D a f g n + errors D a f g (n-T) := by
  induction n with
  | zero => simp [errors]
  | succ n ih =>
    by_cases h : n < T
    · have ub (m : Nat) : errors D a (diff f T) (fun _ => 0) m ≤ m := by
        induction m with
        | zero => exact Nat.le_refl _
        | succ m hm => rw [errors]; split <;> omega
      have := ub (n+1)
      omega
    · have id : n-T+T=n := by omega
      have gm := hg (n-T)
      rw [id] at gm
      have md : n%D = (n-T)%D := by
        conv => lhs; rw [← id,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.add_zero,Nat.mod_mod]
      rw [show n+1-T=n-T+1 by omega, errors, errors,
          errors]
      unfold diff at *
      simp only [if_pos (show T ≤ n by omega),md]
      split <;> split <;> split <;> omega

theorem delayed_append (i : Nat) (js ks : List Nat) :
    delayed i (js ++ ks) = delayed i js + delayed i ks := by
  induction js with
  | nil => simp [delayed]
  | cons j js ih => simp only [List.cons_append,delayed,ih,Nat.add_assoc]

theorem shifted (i T : Nat) (js : List Nat) :
    delayed i (js.map (fun j => j+T)) = if T ≤ i then delayed (i-T) js else 0 := by
  induction js with
  | nil => simp [delayed]
  | cons j js ih =>
    simp only [List.map_cons, delayed, ih]
    rw [show i-(j+T)=i-T-j by omega]
    repeat' first | omega | split

abbrev output (js : List Nat) (i : Nat) := delayed i js

/-- Multiplication by 1+q^T transfers a weight lower bound to any periodic target. -/
theorem filter_loss (D a T n : Nat) (js : List Nat) (g : Nat → Nat)
    (hd : D ∣ T) (hg : ∀ i, g (i+T)%2 = g i%2) :
    errors D a (output (js ++ js.map (fun j => j+T))) (fun _ => 0) n ≤
      T + 2 * errors D a (output js) g n := by
  have e : output (js ++ js.map (fun j => j+T)) = diff (output js) T := by
    funext i
    unfold diff output
    rw [delayed_append,shifted]
  rw [e]
  have := periodic_bound D a T (output js) g hd hg n
  have := mono D a (output js) g (Nat.sub_le n T)
  omega

end PartitionFilter
