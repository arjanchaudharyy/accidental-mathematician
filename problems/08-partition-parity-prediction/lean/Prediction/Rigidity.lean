import Prediction.Stability

/-! A direct specification of the prediction problem, independent of the
convolution machinery. A delay beyond the current index contributes zero. -/
namespace PartitionFilter.Pent
open Ordinary

def prediction (c : Bool) (js : List Nat) (i : Nat) : Nat :=
  (c.toNat + (js.map (fun j => if j ≤ i then p (i-j) else 0)).sum) % 2

def mistakes (c : Bool) (js : List Nat) (n : Nat) : Nat :=
  ((List.range n).filter (fun i => decide (prediction c js i ≠ p i % 2))).length

theorem specification (c : Bool) (js : List Nat) (n : Nat) :
    mistakes c js n = errors 1 0 (output (0::js)) (fun _ => c.toNat) n := by
  have lag (i : Nat) : (js.map (fun j => if j ≤ i then p (i-j) else 0)).sum =
      delayed i js := by
    induction js with
    | nil => rfl
    | cons j xs ih => simp only [List.map_cons,List.sum_cons,delayed,ih]
  unfold mistakes
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih,errors]
    simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, prediction,lag,
      output,delayed, Nat.zero_le, if_true,Nat.sub_zero,Nat.mod_one,true_and]
    cases c <;> simp only [Bool.toNat] <;> split <;> simp only [List.length_nil,
      List.length_cons] <;> split <;> omega

theorem invariant {xs ys : List Nat} (h : xs.Perm ys) (c : Bool) (n : Nat) :
    mistakes c xs n = mistakes c ys n := by
  have eq (i : Nat) : delayed i xs = delayed i ys := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp only [delayed,ih]
    | swap => simp only [delayed]; omega
    | trans _ _ a b => exact a.trans b
  have out : output (0::xs) = output (0::ys) := by
    funext i
    simp only [output, delayed,eq]
  rw [specification,specification,out]

theorem reorder {xs ys : List Nat} (nd : xs.Nodup)
    (sub : xs ⊆ ys) (le : ys.length ≤ xs.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => simp at le; rw [le]
  | cons x xs ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    have hit := sub (List.mem_cons_self ..)
    have len := (List.perm_cons_erase hit).length_eq
    rw [List.length_cons] at len le
    refine List.cons_perm_iff_perm_erase.mpr ⟨hit,ih tail ?_ (by omega)⟩
    intro y hy
    have diff : y ≠ x := by intro e; subst y; contradiction
    exact (List.mem_erase_of_ne diff).mpr (sub (List.mem_cons_of_mem _ hy))

theorem canonical (m n : Nat) (pos : 0<n) (top : n ≤ block m) :
    mistakes false (pairs 1 m) n = 1 := by
  rw [specification]
  change errors 1 0 (output (0::pairs 1 m)) (fun _ => 0) n = 1
  have up := mono 1 0 (output (0::pairs 1 m)) (fun _ => 0) top
  unfold block at up
  rw [one_attained] at up
  have low := mono 1 0 (output (0::pairs 1 m)) (fun _ => 0) (show 1 ≤ n by omega)
  have z : (delayed 0 (0::pairs 1 m) : Int)=1 :=
    Conv.frequency_zero _ 0 (distinct 1 m (by decide)).2.2
  rw [errors,errors] at low
  change 0 + (if 0%1=0 ∧ delayed 0 (0::pairs 1 m)%2 ≠ 0%2 then 1 else 0) ≤ _ at low
  split at low <;> omega

theorem truncated (m n : Nat) (pos : 0<n) (top : n ≤ block m) :
    mistakes false (eulerDelays m n) n = 1 := by
  have eq : mistakes false (eulerDelays m n) n = mistakes false (pairs 1 m) n := by
    have aux (i : Nat) (hi : i < n) (xs : List Nat) :
        delayed i (xs.filter (fun j => decide (j<n))) = delayed i xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        by_cases h : x<n
        · simp [List.filter_cons,h,delayed,ih]
        · simp [List.filter_cons,h,delayed,ih,show ¬ x ≤ i by omega]
    rw [specification,specification]
    suffices ∀ l ≤ n, errors 1 0 (output (0::eulerDelays m n)) (fun _ => 0) l =
        errors 1 0 (output (0::pairs 1 m)) (fun _ => 0) l from this n (Nat.le_refl n)
    intro l
    induction l with
    | zero => intro; rfl
    | succ l ih =>
      intro hl
      rw [errors,errors,ih (by omega)]
      simp only [output,eulerDelays,delayed,aux l hl]
  exact eq.trans (canonical m n pos top)

/-- Every fixed rational exponent a/b below one quarter, with arbitrary
positive multiplier C on the b-th power. The prefix n may vary throughout
the indicated interval. This biconditional includes feasibility. -/
theorem unique_shortest (a b C D : Nat) (exponent : 4*a < b)
    (hc : 0 < C) (hd : 0 < D) :
    ∃ M : Nat, ∀ m ≥ M, ∀ n ≤ block m, g m ≤ n → spaced m n (2*(m/D)+1) →
      ∀ (c : Bool) (js : List Nat), (∀ j ∈ js, 0 < j) →
        (js.length ≤ (eulerDelays m n).length ∧ (mistakes c js n)^b ≤ C*n^a ↔
          c = false ∧ js.Perm (eulerDelays m n)) := by
  let t := 4*a+1
  let r := 4*(t+1)
  obtain ⟨M,rule⟩ := eventual t D hd
  refine ⟨M+C^r+1,?_⟩
  intro m hm n top lower margin c js hp
  have x := blocks m
  change 2*block m = _ at x
  have pos : 0<n := by have := margin 0 (List.mem_cons_self ..); omega
  have nd := (List.nodup_cons.mp (prefix_nd m n)).2
  constructor
  · rintro ⟨len,h⟩
    have small : (mistakes c js n)^r ≤ (block m)^t := by
      have power : a*r+1 ≤ t*b := by
        have w := Nat.mul_le_mul_left t (show 4*a+1 ≤ b by omega)
        rw [Nat.mul_add,Nat.mul_one] at w
        have id : a*r=t*(4*a)+4*a := by
          unfold r; rw [← Nat.mul_assoc,Nat.mul_comm a 4,Nat.mul_add,Nat.mul_one,Nat.mul_comm (4*a) t]
        rw [id]; unfold t at *; omega
      have bound : ((mistakes c js n)^r)^b ≤ ((block m)^t)^b := by
        calc
          _ = ((mistakes c js n)^b)^r := by rw [← Nat.pow_mul,Nat.mul_comm r b,Nat.pow_mul]
          _ ≤ (C*n^a)^r := Nat.pow_le_pow_left h r
          _ = n^(a*r)*C^r := by rw [Nat.mul_pow, Nat.mul_comm (C^r), Nat.pow_mul n a r]
          _ ≤ (block m)^(a*r)*block m :=
            Nat.mul_le_mul (Nat.pow_le_pow_left top _) (by omega)
          _ = (block m)^(a*r+1) := (Nat.pow_succ _ _).symm
          _ ≤ (block m)^(t*b) := Nat.pow_le_pow_right (by omega) power
          _ = _ := Nat.pow_mul _ _ _
      exact Nat.le_of_not_lt (fun l => Nat.not_le_of_lt
        (Nat.pow_lt_pow_left l (by omega)) bound)
    rw [specification] at small
    obtain ⟨bit,eq,sub⟩ := rule m (by omega) n top lower margin js hp len c.toNat small
    exact ⟨by cases c <;> first | rfl | exact False.elim (by exact (by decide : (1:Nat)%2 ≠ 0) bit),
      (reorder nd sub (Nat.le_of_eq eq)).symm⟩
  · rintro ⟨rfl,perm⟩
    rw [perm.length_eq,invariant perm,truncated m n pos top,Nat.one_pow]
    exact ⟨Nat.le_refl _,Nat.mul_pos hc (Nat.pow_pos pos)⟩

/-- A single extra term removes rigidity at budget two, even allowing flips. -/
theorem one_step (m : Nat) (large : 4 ≤ m) :
    mistakes false (pairs 1 m) (block m + 1) = 2 ∧
    ∀ (c : Bool) (js : List Nat), (∀ j ∈ js, 0 < j) →
      mistakes c js (block m + 1) ≤ 1 → 2*m+1 ≤ js.length := by
  constructor
  · rw [specification]; exact (boundary m).1
  intro c js hp h
  rw [specification] at h
  cases c with
  | false => exact (boundary m).2 js hp h
  | true =>
    by_cases short : js.length ≤ 2*m
    · have f := flip_linear m (block m+1) (Nat.le_succ _) js short
      change errors 1 0 (output (0::js)) (fun _ => 1) (block m+1) ≤ 1 at h
      omega
    · omega
end PartitionFilter.Pent
