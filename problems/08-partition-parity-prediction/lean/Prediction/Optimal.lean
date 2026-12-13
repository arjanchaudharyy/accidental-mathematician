import Prediction.ShortFlip

namespace PartitionFilter.Pent
open Ordinary LogD

def tapsBelow (m n : Nat) := (pairs 1 (m+1)).filter (fun j => decide (j<n))

theorem cutoff (n : Nat) (hn : 19 ≤ n) :
    ∃ m, 2 ≤ m ∧ g (1+m) ≤ n ∧ n < g (1+(m+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases base : n+1=19
    · rw [base]; exact ⟨2,by decide,by decide,by decide⟩
    specialize ih (by omega)
    obtain ⟨m,hm,lo,hi⟩ := ih
    by_cases h : n+1 < g (1+(m+1))
    · exact ⟨m,hm,by omega,h⟩
    · refine ⟨m+1,by omega,by omega,?_⟩
      rw [← Nat.add_assoc 1 (m+1),g]
      omega

theorem trim (m n : Nat) (hn : n < g (1+(m+1))) :
    errors 1 0 (output (0::tapsBelow m n)) (fun _ => 0) n ≤ 1 := by
  have same (i : Nat) (hi : i<n) (xs : List Nat) :
      delayed i (xs.filter (fun j => decide (j<n))) = delayed i xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : x<n
      · simp [List.filter_cons,h,delayed,ih]
      · simp [List.filter_cons,h,delayed,ih,show ¬ x ≤ i by omega]
  have eq (l : Nat) (hl : l ≤ n) :
      errors 1 0 (output (0::tapsBelow m n)) (fun _ => 0) l =
      errors 1 0 (output (0::pairs 1 (m+1))) (fun _ => 0) l := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [errors,errors,ih (by omega)]
      simp only [output,tapsBelow,delayed,same l hl]
  rw [eq n (Nat.le_refl _)]
  exact Nat.le_trans (mono _ _ _ _ (Nat.le_of_lt hn)) (Nat.le_of_eq (one_attained _))

theorem forces (m n : Nat) (hn : n < g (1+(m+1))) (js : List Nat)
    (hp : ∀ j ∈ js, 0 < j) (he : countOdd js n ≤ 1) :
    tapsBelow m n ⊆ js := by
  let f : Series := fun i => (delayed i (0::js) : Int)
  have z : f 0=1 := Conv.frequency_zero js 0 hp
  intro x hx
  obtain ⟨mem,lt⟩ := List.mem_filter.mp hx
  have xl : x<n := of_decide_eq_true lt
  have xp := (distinct 1 (m+1) (by decide)).2.2 x mem
  rw [show g 1=1 by rfl] at xp
  have zero (i : Nat) (hi : 0<i) (le : i<n) : f i%2=0 := by
    have a : (supp (n-1) f).length ≤ 1 := by
      unfold f; rw [weight_output,show n-1+1=n by omega]; exact he
    by_cases b : f i%2=0
    · exact b
    have e : [0,i] ⊆ supp (n-1) f := by
      intro j hj
      simp at hj
      rcases hj with rfl|rfl
      · exact mem_supp.mpr ⟨by omega,by rw [z];rfl⟩
      · exact mem_supp.mpr ⟨by omega,by omega⟩
    have l := length_bound (by simp [show 0 ≠ i by omega]) e
    exact False.elim (by simp at l; omega)
  have nd := distinct 1 (m+1) (by decide)
  have nl : (lanes (m+1)).Nodup := List.nodup_cons.mpr ⟨fun h => by
    have a := nd.2.2 0 h; rw [show g 1=1 by rfl] at a; omega,nd.1⟩
  have iso := isolated _ nl f x z (fun j _ jl => zero _ (by omega) (by omega))
  rw [if_pos (show x ∈ lanes (m+1) from List.mem_cons_of_mem _ mem)] at iso
  have a := (expansion n (m+1) x (by omega) (by omega) f).trans iso
  unfold f at a
  rw [Conv.frequency _ _ _ (by omega)] at a
  by_cases h : x ∈ js
  · exact h
  rw [List.count_eq_zero_of_not_mem (by simp [h,show x ≠ 0 by omega] : x ∉ 0::js)] at a
  omega

theorem optimum (n : Nat) (hn : 19 ≤ n) :
    ∃ m, 2 ≤ m ∧ g (1+m) ≤ n ∧ n < g (1+(m+1)) ∧
      (tapsBelow m n).Nodup ∧ (∀ j ∈ tapsBelow m n, 0 < j) ∧
      countOdd (tapsBelow m n) n ≤ 1 ∧
      ∀ js : List Nat, (∀ j ∈ js, 0 < j) → ∀ c : Nat,
        errors 1 0 (output (0::js)) (fun _ => c) n ≤ 1 →
        (tapsBelow m n).length ≤ js.length ∧
        ((tapsBelow m n).length = js.length → c%2=0 ∧ tapsBelow m n ⊆ js) := by
  obtain ⟨m,hm,lo,hi⟩ := cutoff n hn
  obtain ⟨nd,len,low⟩ := distinct 1 (m+1) (by decide)
  have un : (tapsBelow m n).Nodup := nd.filter _
  refine ⟨m,hm,lo,hi,un,fun j h => low j (List.mem_filter.mp h).1,trim m n hi,?_⟩
  intro js hp c he
  have eq (k : Nat) : errors 1 0 (output (0::js)) (fun _ => c) k =
      errors 1 0 (output (0::js)) (fun _ => c%2) k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [errors,ih,Nat.mod_mod]
  rw [eq] at he
  rcases (show c%2=0 ∨ c%2=1 by omega) with a|a
  · rw [a] at he
    have sub := forces m n hi js hp he
    exact ⟨length_bound un sub,fun _ => ⟨a,sub⟩⟩
  · rw [a] at he
    have h := flip_exact m n lo js
    rw [Nat.succ_mul m,Nat.mul_succ m] at h
    have w := Nat.mul_le_mul_left (2*m+1) he
    rw [Nat.mul_one] at w
    have up : (tapsBelow m n).length ≤ 2*(m+1) :=
      Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq len)
    by_cases big : 4 ≤ m
    · have := Nat.mul_le_mul_right m big; omega
    by_cases small : m=2
    · have hh := short_flip 19 8 (by decide) (by decide) table.1 (0::js) (Nat.le_trans (mono _ _ _ _ hn) he)
      rw [List.length_cons] at hh; omega
    have mm : m=3 := by omega
    rw [mm,show g (1+3)=22 by decide] at lo
    have hh := short_flip 22 11 (by decide) (by decide) table.2 (0::js) (Nat.le_trans (mono _ _ _ _ lo) he)
    rw [List.length_cons] at hh
    omega


def packed (js : List Nat) (i : Nat) :=
  (bit 18 (taps 228411 (0::js)) i).toNat

theorem edge18 :
    errors 1 0 (output [0,8,10,11,14,15,16]) (fun _ => 1) 18 = 1 ∧
    (tapsBelow 2 18).length = 6 := by
  have cert : Certified 18 228411 := by unfold Certified; decide
  have eq (l : Nat) (hl : l ≤ 18) (js : List Nat) :
      errors 1 0 (output (0::js)) (fun _ => 1) l =
      errors 1 0 (packed js) (fun _ => 1) l := by
    induction l with
    | zero => rfl
    | succ i ih =>
      have h := filtered cert i hl (0::js)
      rw [errors,errors,ih (by omega)]
      simp only [output,packed,h,Nat.mod_mod]
  rw [eq 18 (Nat.le_refl _) [8,10,11,14,15,16]]
  decide

end PartitionFilter.Pent
