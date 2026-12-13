import Prediction.DyadicTransfer

namespace PartitionFilter.Pent
open Ordinary LogD

def seeds (t u : Nat) := (pairs 1 (2*t)).filter (fun x => decide (x%2=u))

theorem many (t u : Nat) (hu : u<2) : t ≤ (seeds t u).length := by
  suffices ∀ k, k%2=1 → t ≤ ((pairs k (2*t)).filter (fun x => decide (x%2=u))).length from
    this 1 rfl
  intro k hk
  induction t generalizing k with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have h := ih (k+1+1) (by omega)
    rw [Nat.mul_succ]
    simp only [pairs,List.filter_cons]
    by_cases c : g k%2=u
    · simp only [c,decide_true,if_true]
      repeat' first | omega | split | rw [List.length_cons]
    · have d : (g k+k)%2=u := by omega
      simp only [d,decide_true,if_true,c,decide_false,Bool.false_eq_true,if_false]
      repeat' first | omega | split | rw [List.length_cons]

theorem unit_bit (m n : Nat) (hn : n ∈ lanes m) :
    euler (block m) Conv.unitSeries n % 2 = 1 := by
  have lt := (roots m n hn).1
  obtain ⟨nd,_,low⟩ := distinct 1 m (by decide)
  have nl : (lanes m).Nodup := List.nodup_cons.mpr ⟨fun h => by
    have w := low 0 h; rw [show g 1=1 by rfl] at w; omega,nd⟩
  apply (expansion (block m) m n (Nat.le_of_lt lt) lt _).trans
  have h := isolated _ nl Conv.unitSeries n rfl (by
    intro j _ l
    simp [Conv.unitSeries,show n-j≠0 by omega])
  rwa [if_pos hn] at h

def conflict (m x j : Nat) := decide (j ≤ x ∧ x-j ∈ lanes m)

theorem loses (js : List Nat) (m x : Nat) (hx : x ∈ lanes m)
    (miss : source (0::js) 1 (block m) x % 2 ≠ 1) :
    ∃ j ∈ js, conflict m x j = true := by
  have h := unit_bit m x hx
  change Conv.mask (0::js) (euler (block m) Conv.unitSeries) x % 2 ≠ 1 at miss
  simp only [Conv.mask,if_pos (Nat.zero_le x),Nat.sub_zero] at miss
  have hit : source js 1 (block m) x % 2 = 1 := by
    change Conv.mask js (euler (block m) Conv.unitSeries) x % 2 = 1
    omega
  obtain ⟨j,hj,y,hy,e⟩ := source_pair js m x (roots m x hx).1 hit
  refine ⟨j,hj,decide_eq_true ⟨by omega,?_⟩⟩
  rwa [show x-j=y by omega]

def surviving (js : List Nat) (t u : Nat) :=
  (seeds t u).filter (fun x => decide (source (0::js) 1 (block (2*t)) x % 2 = 1))

theorem survivors (js : List Nat) (hp : ∀ j ∈ js, 0<j) (t u V : Nat) (hu : u<2)
    (cap : ∀ j, 0<j → j<block (2*t) → (divisors (24*j)).length ≤ V) :
    t ≤ js.length*V + (surviving js t u).length := by
  let B := block (2*t)
  let bad := (seeds t u).filter (fun x => decide (source (0::js) 1 B x % 2 ≠ 1))
  have nd : (seeds t u).Nodup := (distinct 1 (2*t) (by decide)).1.filter _
  have mem (x : Nat) (h : x ∈ bad) : x ∈ lanes (2*t) :=
    List.mem_cons_of_mem _ (List.mem_filter.mp (List.mem_filter.mp h).1).1
  have b : bad.length ≤ js.length*V := by
    apply cover_count bad js (conflict (2*t)) V
    · intro x hx
      exact loses js _ x (mem x hx) (of_decide_eq_true (List.mem_filter.mp hx).2)
    · intro j hj
      by_cases le : j<B
      · refine Nat.le_trans (capacity (2*t) j (hp j hj) _ ((nd.filter _).filter _) ?_)
          (cap _ (hp j hj) le)
        intro x hx
        obtain ⟨hx',h⟩ := List.mem_filter.mp hx
        exact ⟨mem x hx',of_decide_eq_true h⟩
      · have e : bad.filter (fun x => conflict (2*t) x j) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro x hx
          obtain ⟨hx',h⟩ := List.mem_filter.mp hx
          have lt : x < B := (roots _ _ (mem x hx')).1
          have l : j ≤ x := (of_decide_eq_true h).1
          omega
        simp [e]
  have a : seeds t u ⊆ bad ++ surviving js t u := by
    intro x hx
    rw [List.mem_append]
    by_cases h : source (0::js) 1 B x % 2 = 1
    · exact .inr (List.mem_filter.mpr ⟨hx,decide_eq_true h⟩)
    · exact .inl (List.mem_filter.mpr ⟨hx,decide_eq_true h⟩)
  have w := length_bound nd a
  rw [List.length_append] at w
  have := many t u hu
  omega

/-- Only a finite integer norm equation remains in this reduction. -/
def PellBound (N W : Nat) := ∀ d<N, ∀ xs : List Nat, xs.Nodup →
    (∀ x ∈ xs, x<N ∧ ∃ a b : Nat, a*a=24*x+1 ∧ a*a+1=2*(b*b)+24*d) →
    xs.length ≤ W


theorem half_odd (js : List Nat) (hp : ∀ j ∈ js, 0<j) (t u V W : Nat) (hu : u<2)
    (cap : ∀ j, 0<j → j<block (2*t) → (divisors (24*j)).length ≤ V)
    (pell : PellBound (block (2*t)) W) :
    t ≤ js.length*V +
      (indices (sectionP (0::js) 2 u) (block (2*t)) 1).length * W := by
  let N := block (2*t)
  let xs := surviving js t u
  let ys := indices (sectionP (0::js) 2 u) N 1
  let R := fun x i : Nat => decide (2*i+u ≤ x ∧
    (x-(2*i+u))%2=0 ∧ (x-(2*i+u))/2 ∈ lanes (2*t))
  have mem (x : Nat) (hx : x ∈ xs) : x ∈ lanes (2*t) :=
    List.mem_cons_of_mem _ (List.mem_filter.mp (List.mem_filter.mp hx).1).1
  refine Nat.le_trans (survivors js hp t u V hu cap) (Nat.add_le_add_left ?_ _)
  apply cover_count xs ys R W
  · intro x hx
    have lt : x < N := (roots _ _ (mem x hx)).1
    have bit : source (0::js) 1 N x % 2 = 1 := of_decide_eq_true (List.mem_filter.mp hx).2
    have md : x%2=u := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hx).1).2
    obtain ⟨d,y,eq,odd,gbit⟩ := Conv.odd_source (0::js) 1 N x (Nat.le_of_lt lt) bit
    change x=d+2*y at eq
    have id : 2*(d/2)+u=d := by omega
    refine ⟨d/2,(in_indices ..).mpr ⟨by omega,?_⟩,decide_eq_true ⟨by omega,by omega,?_⟩⟩
    · unfold sectionP; rw [id]; omega
    · rw [expansion N (2*t) y (by omega) (show y<N by omega)] at gbit
      obtain ⟨z,hz,le,w⟩ := mask_witness _ _ _ gbit
      unfold Conv.unitSeries at w
      have e : (x-(2*(d/2)+u))/2=z := by split at w <;> omega
      rwa [e]
  · intro i _
    let zs := xs.filter (fun x => R x i)
    by_cases ne : zs=[]
    · change zs.length ≤ W; simp [ne]
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
    have a := List.mem_filter.mp hx
    have l : 2*i+u ≤ x := (of_decide_eq_true a.2).1
    have lt : x<N := (roots _ _ (mem x a.1)).1
    have nd : xs.Nodup := (((distinct 1 (2*t) (by decide)).1).filter _).filter _
    apply pell (2*i+u) (show 2*i+u<N by omega) _ (nd.filter _)
    intro y hy
    obtain ⟨hy',h⟩ := List.mem_filter.mp hy
    obtain ⟨le,md,hy''⟩ := of_decide_eq_true h
    obtain ⟨yl,a,ha⟩ := roots _ _ (mem y hy')
    obtain ⟨b,hb⟩ := (roots _ _ hy'').2
    exact ⟨yl,a,b,ha,by omega⟩

end PartitionFilter.Pent
