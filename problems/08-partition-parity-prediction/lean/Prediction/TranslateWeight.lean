import Prediction.Weight
import Prediction.Convolution
import Prediction.PeriodicLoss

namespace PartitionFilter.LogD
open Ordinary

/-- Support of the integral lift counts exactly the nonzero parity bits. -/
private theorem weight_prefix (n : Nat) (f : Nat → Nat) :
    ((List.range n).filter (fun i => decide ((f i : Int) % 2 = 1))).length =
      errors 1 0 f (fun _ => 0) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih,errors]
    by_cases h : (f n : Int) % 2 = 1
    · have hn : f n % 2 ≠ 0 := by omega
      simp [h,hn,show n%1 = 0 by omega]
    · have hn : f n % 2 = 0 := by omega
      simp [h,hn,show n%1 = 0 by omega]

theorem weight_output (b : Nat) (js : List Nat) :
    (supp b (fun i => (delayed i js : Int))).length =
      errors 1 0 (output js) (fun _ => 0) (b+1) :=
  weight_prefix (b+1) (output js)

/-- An odd multiplicity in the truncated mask requires a lag in the list. -/
theorem weight_euler (b : Nat) (js : List Nat) :
    (supp b (euler b (fun i => (delayed i js : Int)))).length ≤ js.length := by
  apply length_bound (supp_nodup _ _)
  intro n hn
  obtain ⟨le,h⟩ := mem_supp.mp hn
  rw [Conv.frequency js b n le] at h
  by_cases m : n ∈ js
  · exact m
  · rw [List.count_eq_zero_of_not_mem m] at h
    omega

end PartitionFilter.LogD
