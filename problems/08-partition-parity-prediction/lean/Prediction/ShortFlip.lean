import Prediction.Flip
namespace PartitionFilter.Pent
open Ordinary LogD

def model (d : Nat) : Series := fun i => if i=d then 0 else 1

def cost (n d : Nat) := wt (n-1) (Conv.mask (lanes 3) (model d))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem table :
    ((List.range 20).all (fun d => decide (8 ≤ cost 19 d))) = true ∧
    ((List.range 23).all (fun d => decide (11 ≤ cost 22 d))) = true := by
  decide

theorem short_flip (n w : Nat) (hn : 0<n) (le : n ≤ 22)
    (tab : (List.range (n+1)).all (fun d => decide (w ≤ cost n d)) = true)
    (js : List Nat) (he : errors 1 0 (output js) (fun _ => 1) n ≤ 1) :
    w ≤ js.length := by
  rw [← size] at he
  obtain ⟨d,hd,hm⟩ : ∃ d ≤ n, ∀ i<n, (i ∈ misses js n ↔ i=d) := by
    cases e : misses js n with
    | nil => exact ⟨n,Nat.le_refl _,by intro i hi; simp [Nat.ne_of_lt hi]⟩
    | cons d ds =>
      rw [e,List.length_cons] at he
      have h := List.mem_filter.mp (show d ∈ misses js n by simp [e])
      have a := List.mem_range.mp h.1
      have b : ds=[] := List.length_eq_zero_iff.mp (by omega)
      exact ⟨d,by omega,by simp [b]⟩
  let f : Series := fun i => (delayed i js : Int)
  have eq (xs : List Nat) (i : Nat) (hi : i<n) :
      Conv.mask xs f i % 2 = Conv.mask xs (model d) i % 2 := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      have h := hm (i-j) (by omega)
      simp only [misses,List.mem_filter,List.mem_range,decide_eq_true_eq] at h
      simp only [Conv.mask,f,model] at *
      repeat' first | omega | split
  have ub := weight_euler (n-1) js
  have lb := of_decide_eq_true (List.all_eq_true.mp tab d (List.mem_range.mpr (by omega)))
  refine Nat.le_trans lb (Nat.le_trans (length_bound (supp_nodup _ _) ?_) ub)
  intro i hi
  obtain ⟨l,o⟩ := mem_supp.mp hi
  refine mem_supp.mpr ⟨l,?_⟩
  have x : i < g (1+3) := by rw [show g (1+3)=22 by decide];omega
  exact (expansion _ 3 i l x f).trans ((eq (lanes 3) i (by omega)).trans o)
end PartitionFilter.Pent
