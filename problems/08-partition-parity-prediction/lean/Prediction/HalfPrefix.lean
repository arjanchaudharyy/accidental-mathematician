import Prediction.HalfOdd

namespace PartitionFilter.Pent
open Ordinary LogD

theorem error_set (js : List Nat) (u n : Nat) :
    ((List.range n).filter (fun i => decide (i%2=u ∧ delayed i js%2=0))).length =
      errors 2 u (output js) (fun _ => 1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih,errors]
    by_cases h : delayed n js%2=0
    · by_cases e : n%2=u <;> simp [output,h,e]
    · simp [output,h,show delayed n js%2=1 by omega]

theorem to_prefix (js : List Nat) (u m n : Nat) (hu : u<2) (hn : 2*block m ≤ n) :
    (indices (sectionP js 2 u) (block m) 0).length ≤
      errors 2 u (output js) (fun _ => 1) n := by
  rw [← error_set]
  let xs := indices (sectionP js 2 u) (block m) 0
  let ys := xs.map (fun i => 2*i+u)
  have nd : xs.Nodup := List.nodup_range.filter _
  have ndy : ys.Nodup := by
    unfold ys
    rw [List.Nodup,List.pairwise_map]
    exact nd.imp (by intro i j h; dsimp; omega)
  have sz : ys.length = xs.length := List.length_map _
  change xs.length ≤ _
  rw [← sz]
  apply length_bound ndy
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  obtain ⟨le,bit⟩ := (in_indices ..).mp hj
  unfold sectionP at bit
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨by omega,by omega⟩⟩

theorem fit (n : Nat) (hn : 2 ≤ n) :
    ∃ m, 2*block m ≤ n ∧ n < 10*((m+1)*(m+1)) := by
  suffices ∃ m, 2*block m ≤ n ∧ n < 2*block (m+1) by
    obtain ⟨m,h,l⟩ := this
    have e := blocks (m+1)
    unfold block at l
    refine ⟨m,h,?_⟩
    rw [Nat.succ_mul m,Nat.mul_succ m] at e ⊢
    omega
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : n+1=2
    · rw [eq]; exact ⟨0,by decide,by decide⟩
    obtain ⟨m,h,l⟩ := ih (by omega)
    by_cases e : n+1 < 2*block (m+1)
    · exact ⟨m,by omega,e⟩
    · refine ⟨m+1,by omega,?_⟩
      unfold block at *
      rw [← Nat.add_assoc 1 (m+1),g]
      omega

/-- A uniform all-prefix estimate with no analytic hypotheses or hidden threshold. -/
theorem flipped_half_prefix (js : List Nat) (u n : Nat) (hu : u<2)
    (large : 640*((js.length+1)*(js.length+1)) ≤ n) :
    n < 160*((errors 2 u (output (0::js)) (fun _ => 1) n)^2) := by
  have pos : 0 < (js.length+1)*(js.length+1) := Nat.mul_pos (Nat.succ_pos js.length) (Nat.succ_pos js.length)
  obtain ⟨m,lo,hi⟩ := fit n (by omega)
  have short : 8*(0::js).length ≤ m+1 := by
    rw [List.length_cons]
    by_cases e : m+1 ≤ 8*(js.length+1)
    · have a := Nat.mul_le_mul e e
      rw [Nat.mul_mul_mul_comm 8 _ 8] at a; omega
    · omega
  have l := Nat.le_trans (half_uniform (0::js) m u hu short)
    (Nat.mul_le_mul_left 4 (to_prefix _ _ _ _ hu lo))
  have v := Nat.mul_le_mul l l
  rw [Nat.mul_mul_mul_comm 4 _ 4] at v
  rw [Nat.pow_two]; omega
end PartitionFilter.Pent
