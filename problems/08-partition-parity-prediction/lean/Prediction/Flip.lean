import Prediction.PentCover

namespace PartitionFilter.Pent
open Ordinary LogD

/-- Places where exactly one member of a pentagonal pair has appeared. -/
def gaps (k : Nat) : Nat → List Nat
  | 0 => []
  | t+1 => ((List.range k).map (fun i => g k+i)) ++ gaps (k+1) t

theorem gaps_length (k t : Nat) :
    2*(gaps k t).length + t = 2*k*t+t*t := by
  induction t generalizing k with
  | zero => simp [gaps]
  | succ t ih =>
    have := ih (k+1)
    rw [Nat.mul_succ 2 k,Nat.add_mul] at this
    rw [gaps,List.length_append,List.length_map,List.length_range,
      Nat.mul_succ (2*k),Nat.succ_mul t,Nat.mul_succ t]
    omega

def ones : Series := fun _ => 1

theorem outside (k t i : Nat) (h : i ∉ gaps k t) :
    Conv.mask (pairs k t) ones i % 2 = 0 := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih =>
    rw [gaps,List.mem_append] at h
    have e := ih (k+1) (fun a => h (.inr a))
    have no (l : g k ≤ i) (u : i < g k+k) : False :=
      h (.inl (List.mem_map.mpr ⟨i-g k,List.mem_range.mpr (by omega),by omega⟩))
    simp only [pairs,Conv.mask,ones] at *
    have := show ¬(g k ≤ i ∧ i < g k+k) from fun a => no a.1 a.2
    split <;> split <;> omega

def misses (js : List Nat) (n : Nat) :=
  (List.range n).filter (fun i => decide (delayed i js % 2 = 0))

theorem size (js : List Nat) (n : Nat) :
    (misses js n).length = errors 1 0 (output js) (fun _ => 1) n := by
  unfold misses
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih,errors]
    by_cases h : delayed n js % 2 = 0
    · simp [output,h,show n%1=0 by omega]
    · simp [output,h,show delayed n js % 2=1 by omega]

def sumsList (xs ys : List Nat) := xs.flatMap (fun x => ys.map (fun y => x+y))

theorem sums_length (xs ys : List Nat) :
    (sumsList xs ys).length = xs.length * ys.length := by
  unfold sumsList
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem agree (xs js : List Nat) (n i : Nat) (hi : i<n)
    (h : i ∉ sumsList xs (misses js n)) :
    Conv.mask xs (fun j => (delayed j js : Int)) i % 2 = Conv.mask xs ones i % 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold sumsList at h
    rw [List.flatMap_cons,List.mem_append] at h
    have e := ih (fun a => h (.inr a))
    have odd (l : x ≤ i) : delayed (i-x) js % 2 ≠ 0 := by
      intro a
      exact h (.inl (List.mem_map.mpr ⟨i-x,List.mem_filter.mpr
        ⟨List.mem_range.mpr (by omega),decide_eq_true a⟩,by omega⟩))
    simp only [Conv.mask,ones] at *
    split <;> omega

/-- Complemented predictors admit a full square-root bound without a divisor loss. -/
theorem flip_exact (m n : Nat) (hn : g (1+m) ≤ n) (js : List Nat) :
    (m+1)*(m+1) ≤ js.length+1 +
      (2*m+1)*errors 1 0 (output (0::js)) (fun _ => 1) n := by
  let N := g (1+m)
  let f : Series := fun j => (delayed j (0::js) : Int)
  have h : List.range N ⊆ gaps 1 m ++ supp N (euler N f) ++
      sumsList (lanes m) (misses (0::js) n) := by
    intro i hi
    have lt := List.mem_range.mp hi
    rw [List.mem_append,List.mem_append]
    by_cases gap : i ∈ gaps 1 m
    · exact .inl (.inl gap)
    by_cases err : i ∈ sumsList (lanes m) (misses (0::js) n)
    · exact .inr err
    apply Or.inl; apply Or.inr; apply mem_supp.mpr
    refine ⟨Nat.le_of_lt lt,?_⟩
    rw [expansion N m i (Nat.le_of_lt lt) lt f]
    have e := agree _ _ _ i (Nat.lt_of_lt_of_le lt hn) err
    have a := outside 1 m i gap
    change Conv.mask (lanes m) f i % 2 = 1
    unfold f
    rw [e]
    simp only [lanes,Conv.mask,ones,if_pos (Nat.zero_le i)] at *
    omega
  have le := length_bound List.nodup_range h
  rw [List.length_range,List.length_append,List.length_append,sums_length,size,
    lanes,List.length_cons,(distinct 1 m (by decide)).2.1] at le
  have w : (supp N (euler N f)).length ≤ js.length+1 := weight_euler _ (0::js)
  have gg := gaps_length 1 m
  have e := formula (1+m)
  rw [Nat.add_mul 1 m,Nat.one_mul,Nat.mul_add m,Nat.mul_one] at e
  rw [Nat.succ_mul m,Nat.mul_succ m]
  unfold N at le w
  omega

theorem flip_linear (m n : Nat) (hn : g (1+m) ≤ n) (js : List Nat)
    (short : js.length ≤ 2*m) :
    m ≤ 3*errors 1 0 (output (0::js)) (fun _ => 1) n := by
  by_cases z : m=0
  · omega
  have h := flip_exact m n hn js
  rw [Nat.succ_mul m,Nat.mul_succ m] at h
  let A := errors 1 0 (output (0::js)) (fun _ => 1) n
  have e := Nat.mul_le_mul_right A (show 2*m+1 ≤ m*3 by omega)
  rw [Nat.mul_assoc] at e
  apply Nat.le_of_mul_le_mul_left _ (show 0<m by omega)
  change m*m ≤ m*(3*A)
  unfold A at *
  omega

/-- The lag budget is subtracted at unit cost for either constant. -/
theorem sharp_power (r : Nat) (hr : 0<r) :
    ∃ C : Nat, ∀ m n : Nat, g (1+m) ≤ n →
      ∀ js : List Nat, (∀ j ∈ js, 0 < j) → ∀ c : Nat,
      (2*m-js.length)^r ≤
        (errors 1 0 (output (0::js)) (fun _ => c) n)^r * (C*n) := by
  obtain ⟨C,h⟩ := maximum r hr
  refine ⟨C+6^r,?_⟩
  intro m n hn js hp c
  have en : 0<n := by rw [Nat.add_comm 1,g] at hn; omega
  by_cases short : js.length ≤ 2*m
  · let u := c%2
    have eq (k : Nat) : errors 1 0 (output (0::js)) (fun _ => c) k =
        errors 1 0 (output (0::js)) (fun _ => u) k := by
      induction k with
      | zero => rfl
      | succ k ih => simp only [errors,ih,u,Nat.mod_mod]
    rw [eq]
    rcases (show u=0 ∨ u=1 by unfold u; omega) with a|a
    · rw [a]
      obtain ⟨V,le,cap⟩ := h n
      have w := odd_exact m n V hn cap js hp
      have e : 2*m-js.length ≤ countOdd js n * V :=
        Nat.le_trans (Nat.sub_le_iff_le_add'.mpr w)
          (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      have t := Nat.pow_le_pow_left e r
      rw [Nat.mul_pow] at t
      exact Nat.le_trans t (Nat.mul_le_mul_left _ (Nat.le_trans le
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))))
    · rw [a]
      have w := flip_linear m n hn js short
      have t := Nat.pow_le_pow_left (show 2*m-js.length ≤
        errors 1 0 (output (0::js)) (fun _ => 1) n * 6 by omega) r
      rw [Nat.mul_pow] at t
      exact Nat.le_trans t (Nat.mul_le_mul_left _
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ en)))
  · rw [Nat.sub_eq_zero_of_le (by omega : 2*m ≤ js.length),Nat.zero_pow hr]
    exact Nat.zero_le _


theorem one_minimum (m n : Nat) (hm : 3 ≤ m) (hn : g (1+m) ≤ n)
    (js : List Nat) (hp : ∀ j ∈ js, 0 < j) (c : Nat)
    (he : errors 1 0 (output (0::js)) (fun _ => c) n ≤ 1) :
    2*m ≤ js.length := by
  have eq (k : Nat) : errors 1 0 (output (0::js)) (fun _ => c) k =
      errors 1 0 (output (0::js)) (fun _ => c%2) k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [errors,ih,Nat.mod_mod]
  rw [eq] at he
  rcases (show c%2=0 ∨ c%2=1 by omega) with a|a
  · rw [a] at he
    obtain ⟨_,h⟩ := maximum 1 (by decide)
    obtain ⟨V,_,cap⟩ := h n
    have w := odd_exact m n V hn cap js hp
    rw [Nat.sub_eq_zero_of_le (show countOdd js n ≤ 1 from he),Nat.zero_mul] at w
    omega
  · rw [a] at he
    have h := flip_exact m n hn js
    rw [Nat.succ_mul m,Nat.mul_succ m] at h
    have w := Nat.mul_le_mul_left (2*m+1) he
    rw [Nat.mul_one] at w
    have := Nat.mul_le_mul_right m hm
    omega

theorem one_attained (m : Nat) :
    errors 1 0 (output (0::pairs 1 m)) (fun _ => 0) (g (1+m)) = 1 := by
  have aux (n : Nat) (hn : n ≤ g (1+m)) :
      errors 1 0 (output (0::pairs 1 m)) (fun _ => 0) n =
        if n=0 then 0 else 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [errors,ih (by omega)]
      simp only [output,one_error m n hn]
      repeat' first | omega | split
  rw [aux _ (Nat.le_refl _),if_neg]
  rw [Nat.add_comm 1,g]; omega

/-- On these prefixes, even hindsight and the choice of either bit cannot
    improve the cost of the explicit list if only one mistake is allowed. -/
theorem threshold (m s : Nat) (hm : 3 ≤ m) :
    (∃ js : List Nat, js.Nodup ∧ js.length ≤ s ∧ (∀ j ∈ js, 0 < j) ∧
      ∃ c : Nat, errors 1 0 (output (0::js)) (fun _ => c) (g (1+m)) ≤ 1)
      ↔ 2*m ≤ s := by
  constructor
  · rintro ⟨js,_,len,hp,c,he⟩
    exact Nat.le_trans (one_minimum m _ hm (Nat.le_refl _) js hp c he) len
  · intro h
    obtain ⟨nd,len,low⟩ := distinct 1 m (by decide)
    exact ⟨pairs 1 m,nd,by omega,low,0,Nat.le_of_eq (one_attained m)⟩

end PartitionFilter.Pent
