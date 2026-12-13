import Std

namespace PartitionFilter

def sigma (n : Nat) := ((List.range (n+1)).filter (fun d => decide (d ∣ n))).sum

private theorem paired (l : List Nat) (f : Nat → Nat) (nd : l.Nodup)
    (pair : ∀ i ∈ l, f i ∈ l ∧ f (f i) = i ∧ f i ≠ i) :
    l.length % 2 = 0 := by
  cases l with
  | nil => rfl
  | cons x xs =>
    obtain ⟨_hx,hd⟩ := List.nodup_cons.mp nd
    obtain ⟨h1,h2,h3⟩ := pair x (by simp)
    have mem : f x ∈ xs := (List.mem_cons.mp h1).resolve_left h3
    have rem : ∀ i ∈ xs.erase (f x), f i ∈ xs.erase (f x) ∧
        f (f i) = i ∧ f i ≠ i := by
      intro i hi
      have hx := List.mem_of_mem_erase hi
      obtain ⟨hm,he,hn⟩ := pair i (List.mem_cons_of_mem _ hx)
      refine ⟨?_,he,hn⟩
      have ne : f i ≠ f x := by
        intro e
        rw [e,h2] at he
        exact _hx (he.symm ▸ hx)
      apply (List.mem_erase_of_ne ne).mpr
      apply (List.mem_cons.mp hm).resolve_left
      intro e
      rw [e] at he
      exact hd.not_mem_erase (a := f x) (he.symm ▸ hi)
    have ih := paired (xs.erase (f x)) f (hd.erase _) rem
    rw [List.length_erase_of_mem mem] at ih
    have p : 0 < xs.length := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega
termination_by l.length
decreasing_by
  subst l; rw [List.length_erase_of_mem mem,List.length_cons]; omega

private theorem odd_sum (l : List Nat) (h : ∀ i ∈ l, i%2 = 1) :
    l.sum%2 = l.length%2 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have sum := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    rw [List.sum_cons,List.length_cons]
    omega

theorem sigma_odd (n : Nat) (hn : n%2=1) : sigma n % 2 = 1 ↔ ∃ k, n=k*k := by
  let l := (List.range (n+1)).filter (fun d => decide (d ∣ n))
  let f := fun i => n/i
  have np : 0 < n := by omega
  have nd : l.Nodup := List.nodup_range.sublist List.filter_sublist
  have mem (i : Nat) : i ∈ l ↔ i ∣ n := by
    simp only [l,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd np h),h⟩⟩
  have mul (i : Nat) (hi : i ∈ l) : i * f i = n := Nat.mul_div_cancel' ((mem i).mp hi)
  have odd (i : Nat) (hi : i ∈ l) : i%2 = 1 := by
    apply Classical.byContradiction; intro bad
    have eq := mul i hi
    rw [← eq,Nat.mul_mod,show i%2 = 0 by omega,Nat.zero_mul] at hn
    contradiction
  have pair (i : Nat) (hi : i ∈ l) : f i ∈ l ∧ f (f i) = i := by
    have h : f i ∈ l := (mem _).mpr ⟨i, (mul i hi).symm.trans (Nat.mul_comm _ _)⟩
    have hp := Nat.pos_of_dvd_of_pos ((mem _).mp h) np
    exact ⟨h, Nat.eq_of_mul_eq_mul_left hp ((mul _ h).trans
      ((mul _ hi).symm.trans (Nat.mul_comm _ _)))⟩
  change l.sum%2 = 1 ↔ _
  rw [odd_sum _ odd]
  constructor
  · intro h
    apply Classical.byContradiction; intro bad
    have ev := paired l f nd (by
      intro i hi
      exact ⟨(pair i hi).1,(pair i hi).2,fun e => bad ⟨i, by rw [← mul i hi,e]⟩⟩)
    omega
  · rintro ⟨k,hk⟩
    have hm := (mem k).mpr ⟨k,hk⟩
    have kp := Nat.pos_of_dvd_of_pos ((mem k).mp hm) np
    have fixk := Nat.eq_of_mul_eq_mul_left kp ((mul k hm).trans hk)
    have ev := paired (l.erase k) f (nd.erase _) (by
      intro i hi
      have hi' := List.mem_of_mem_erase hi
      obtain ⟨hf,he⟩ := pair i hi'
      have ne : i ≠ k := by
        intro e; subst i; exact nd.not_mem_erase hi
      refine ⟨(List.mem_erase_of_ne ?_).mpr hf,he,?_⟩
      · intro e
        rw [e,fixk] at he
        exact ne he.symm
      · intro e
        have h := (mul i hi').trans hk
        rw [e] at h
        rcases Nat.lt_or_gt_of_ne ne with lt|gt
        · exact (Nat.ne_of_lt (Nat.mul_lt_mul_of_lt_of_le lt (Nat.le_of_lt lt) kp)) h
        · exact (Nat.ne_of_lt (Nat.mul_lt_mul_of_lt_of_le gt (Nat.le_of_lt gt)
            (by omega))) h.symm)
    rw [List.length_erase_of_mem hm] at ev
    have p : 0 < l.length := List.length_pos_of_mem hm
    omega
end PartitionFilter
