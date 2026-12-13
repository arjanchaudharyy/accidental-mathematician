import Prediction.OddDivisors
import ParkinShanks.Frobenius

namespace PartitionFilter.LogD
open Ordinary

def term (j : Nat) : Series := fun n => if 0<n ∧ j ∣ n then (j:Int) else 0

def sums : Nat → Series
  | 0 => fun _ => 0
  | b+1 => fun n => sums b n + term (b+1) n

private theorem appendOne (xs : List Nat) (n : Nat) :
    (xs ++ [n]).sum = xs.sum + n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.cons_append,List.sum_cons,ih,List.sum_cons,Nat.add_assoc]

private theorem partial_sum (b n : Nat) (hn : 0 < n) :
    sums b n = (((List.range (b+1)).filter (fun d => decide (d ∣ n))).sum : Int) := by
  induction b with
  | zero =>
    rw [sums,List.range_succ]
    simp [Nat.ne_of_gt hn]
  | succ b ih =>
    simp only [sums,ih]
    rw [List.range_succ (n := b+1),List.filter_append]
    by_cases h : b+1 ∣ n
    · simp [term,hn,h,appendOne]
    · simp [term,hn,h]

theorem sums_sigma (b n : Nat) (h : n ≤ b) :
    sums b n = if n=0 then 0 else (sigma n : Int) := by
  by_cases he : n = 0
  · subst n
    induction b with
    | zero => rfl
    | succ b ih => simp [sums,ih (Nat.zero_le b),term]
  rw [if_neg he]
  have hn : 0 < n := by omega
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hb : n = b+1
    · rw [hb,partial_sum _ _ (by omega)]; rfl
    · have nd : ¬ (b+1 ∣ n) := fun d => by have := Nat.le_of_dvd hn d; omega
      simp only [sums,ih (by omega)]
      simp [term,nd]

theorem term_strip (j : Nat) (hj : 0<j) :
    strip j (term j) = fun n => if n=j then (j:Int) else 0 := by
  funext n
  unfold strip term
  by_cases he : n=j
  · subst n; simp [hj]
  by_cases le : j ≤ n
  · have eq : j ∣ n-j ↔ j ∣ n := by
      rw [Nat.dvd_add_iff_right (Nat.dvd_refl j),Nat.add_sub_of_le le]
    simp [he,le,show 0<n by omega,show 0<n-j by omega,eq]
  · have bad : ¬ (0<n ∧ j ∣ n) := fun h => le (Nat.le_of_dvd h.1 h.2)
    simp [bad,he,le]

end PartitionFilter.LogD
