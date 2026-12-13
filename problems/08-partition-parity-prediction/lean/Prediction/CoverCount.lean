import Std

namespace PartitionFilter

theorem cover_count (ks iset : List Nat) (R : Nat → Nat → Bool) (B : Nat)
    (h : ∀ k ∈ ks, ∃ i ∈ iset, R k i = true)
    (each : ∀ i ∈ iset, (ks.filter (fun k => R k i)).length ≤ B) :
    ks.length ≤ iset.length * B := by
  induction iset generalizing ks with
  | nil =>
    cases ks with
    | nil => simp
    | cons k ks => have := h k (by simp); simp at this
  | cons i iset ih =>
    have a := each i (by simp)
    have e : ks.length = (ks.filter (fun k => R k i)).length +
        (ks.filter (fun k => !(R k i))).length := by
      clear a h each
      induction ks with
      | nil => simp
      | cons k ks hk =>
        cases hk' : R k i <;> simp [List.filter_cons,hk'] <;> omega
    have b := ih (ks.filter (fun k => !(R k i))) (by
      intro k hk
      obtain ⟨mem,ne⟩ := List.mem_filter.mp hk
      obtain ⟨j,hj,r⟩ := h k mem
      rcases List.mem_cons.mp hj with eq|eq
      · subst j; simp [r] at ne
      · exact ⟨j,eq,r⟩) (by
      intro j hj
      refine Nat.le_trans ?_ (each j (List.mem_cons_of_mem _ hj))
      clear e a each h
      induction ks with
      | nil => simp
      | cons k ks hk =>
        cases x : R k i <;> cases y : R k j <;> simp [List.filter_cons,x,y] at hk ⊢ <;> omega)
    rw [List.length_cons,Nat.succ_mul]
    omega

private theorem sq_inj {a b : Nat} (e : a*a=b*b) : a=b := by
  have aux (x y : Nat) (xy : x < y) : x*x < y*y :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt xy))
      (Nat.mul_lt_mul_of_pos_right xy (by omega))
  exact Nat.le_antisymm (Nat.le_of_not_lt (fun h => (Nat.ne_of_lt (aux b a h)) e.symm))
    (Nat.le_of_not_lt (fun h => (Nat.ne_of_lt (aux a b h)) e))

theorem exceptional_count (ks bad : List Nat) (nd : ks.Nodup) :
    ks.length ≤ bad.length + (ks.filter (fun k => decide (k*k ∉ bad))).length := by
  have h := cover_count (ks.filter (fun k => decide (k*k ∈ bad))) bad
    (fun k i => decide (k*k=i)) 1 (by
      intro k hk
      exact ⟨k*k,of_decide_eq_true (List.mem_filter.mp hk).2,by simp⟩) (by
      intro i _
      have aux (xs : List Nat) (hn : xs.Nodup) :
          (xs.filter (fun k => decide (k*k=i))).length ≤ 1 := by
        induction xs with
        | nil => simp
        | cons x xs ih =>
          obtain ⟨ne,tail⟩ := List.nodup_cons.mp hn
          by_cases h : x*x=i
          · have empty : xs.filter (fun k => decide (k*k=i)) = [] := by
              apply List.eq_nil_iff_forall_not_mem.mpr
              intro k hk
              obtain ⟨mem,eq⟩ := List.mem_filter.mp hk
              have w := sq_inj ((of_decide_eq_true eq).trans h.symm)
              exact ne (w ▸ mem)
            simp [List.filter_cons,h,empty]
          · simpa [List.filter_cons,h] using ih tail
      exact aux _ (nd.filter _))
  rw [Nat.mul_one] at h
  have e : ks.length = (ks.filter (fun k => decide (k*k ∈ bad))).length +
      (ks.filter (fun k => decide (k*k ∉ bad))).length := by
    clear h nd
    induction ks with
    | nil => simp
    | cons k ks ih =>
      by_cases z : k*k ∈ bad <;> simp [List.filter_cons,z] at ih ⊢ <;> omega
  omega

def oddsTo (t : Nat) := (List.range t).map (fun i => 2*i+1)

theorem oddsTo_nodup (t : Nat) : (oddsTo t).Nodup := by
  unfold oddsTo
  rw [List.Nodup,List.pairwise_map]
  exact List.nodup_range.imp (fun {a b} ne he => ne (by omega))
end PartitionFilter
