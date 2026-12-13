import Prediction.OddDivisors

namespace PartitionFilter

/-- Distinct k in a difference of two squares give distinct first factors.
Erase each chosen factor as the corresponding k is removed. -/
private theorem count_factors (i : Nat) (ks ds : List Nat) (nd : ks.Nodup)
    (ok : ∀ k ∈ ks, ∃ j, j < k ∧ k-j ∈ ds ∧ i = (k-j)*(k+j)) :
    ks.length ≤ ds.length := by
  induction ks generalizing ds with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨nk,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨j,hj,mem,fac⟩ := ok k (by simp)
    have bound := ih (ds.erase (k-j)) tail (by
      intro m hm
      obtain ⟨u,hu,mem',fac'⟩ := ok m (List.mem_cons_of_mem _ hm)
      have ne : m-u ≠ k-j := by
        intro h
        rw [h] at fac'
        have eq := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k-j) (fac.symm.trans fac')
        exact nk ((by omega : m=k) ▸ hm)
      exact ⟨u,hu,(List.mem_erase_of_ne ne).mpr mem',fac'⟩)
    have pos := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem] at bound
    rw [List.length_cons]
    omega

/-- Odd k and even offset i make k²-i odd, so odd sigma forces a square.
The restriction on i excludes the twice-square case for even arguments. -/
theorem square_count (i : Nat) (hi : 0 < i) (even : i%2=0)
    (ks : List Nat) (nd : ks.Nodup)
    (ok : ∀ k ∈ ks, k%2=1 ∧ i<k*k ∧ sigma (k*k-i)%2=1) :
    ks.length ≤ ((List.range (i+1)).filter (fun d => decide (d ∣ i))).length := by
  apply count_factors i _ _ nd
  intro k hk
  obtain ⟨ho,lt,par⟩ := ok k hk
  have sq : (k*k)%2 = 1 := by rw [Nat.mul_mod,ho]
  obtain ⟨j,hj⟩ := (sigma_odd (k*k-i) (by omega)).mp par
  have jl : j < k := by
    apply Nat.lt_of_not_ge
    intro ge
    have := Nat.mul_le_mul ge ge
    omega
  have fac : i = (k-j)*(k+j) := by
    rw [Nat.sub_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm j k]
    omega
  have dv : k-j ∣ i := ⟨k+j,fac⟩
  have le := Nat.le_of_dvd hi dv
  exact ⟨j,jl,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true dv⟩,fac⟩

end PartitionFilter
