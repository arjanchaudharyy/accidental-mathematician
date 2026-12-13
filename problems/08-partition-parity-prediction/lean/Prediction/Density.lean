import Prediction.Rigidity

namespace PartitionFilter.Pent

private theorem growing {i j : Nat} (le : i ≤ j) : g i ≤ g j := by
  induction j with
  | zero => rw [show i=0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq]; exact Nat.le_refl _
    have := ih (by omega)
    rw [g]; omega

private theorem locate (n : Nat) (h : 19 ≤ n) :
    ∃ m, 1 ≤ m ∧ g m ≤ n ∧ n < block m := by
  obtain ⟨k,_,lo,hi⟩ := cutoff n h
  refine ⟨1+k,by omega,lo,?_⟩
  unfold block
  rwa [show 1+(1+k)=1+(k+1) by omega]

/-- A union bound implemented by a list, allowing repeated entries. -/
def bands (xs : List Nat) (w : Nat) :=
  xs.flatMap (fun x => (List.range w).map (fun y => x+1+y))

theorem bands_length (xs : List Nat) (w : Nat) :
    (bands xs w).length = xs.length*w := by
  unfold bands
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem exceptional_bound (K L : Nat) (hk : 1 ≤ K) :
    2*((bands (lanes K) (2*(K/(12*L)))).length*L) ≤ g K := by
  rw [bands_length,lane_count]
  have h := Nat.div_mul_le_self K (12*L)
  have a := Nat.mul_le_mul_right (2*(K/(12*L))) (show 2*K+1 ≤ 3*K by omega)
  have b := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right L a)
  have e : 2*(3*K*(2*(K/(12*L)))*L) = K*(K/(12*L)*(12*L)) := by
    rw [show 12=2*3*2 by decide] <;> ac_rfl
  have low := Nat.mul_le_mul_right K hk
  rw [Nat.one_mul] at low
  have f := formula K
  exact Nat.le_trans b (e ▸ (show K*(K/(12*L)*(12*L)) ≤ g K from
    Nat.le_trans (Nat.mul_le_mul_left K h) (by omega)))

/-- For each reciprocal tolerance 1/L the exceptional prefix lengths up to X
fit into a list of length at most X/L, for every sufficiently large X.
All competing predictors are quantified after the list is chosen. -/
theorem density_one (a b C : Nat) (exponent : 4*a < b) (hc : 0<C) :
    ∀ L : Nat, 0<L → ∃ X₀ : Nat, ∀ X ≥ X₀, ∃ bad : List Nat,
      bad.length*L ≤ X ∧ ∀ n ≤ X, n ∉ bad →
        ∃ m, g m ≤ n ∧ n < block m ∧
        ∀ (c : Bool) (js : List Nat), (∀ j ∈ js, 0 < j) →
          (js.length ≤ (eulerDelays m n).length ∧ (mistakes c js n)^b ≤ C*n^a ↔
            c = false ∧ js.Perm (eulerDelays m n)) := by
  intro L hl
  let D := 12*L
  have hd : 0<D := Nat.mul_pos (by decide) hl
  obtain ⟨M,rule⟩ := unique_shortest a b C D exponent hc hd
  let T := 19 + g M
  refine ⟨19+2*(T*L),?_⟩
  intro X large
  obtain ⟨K,hk,lo,hi⟩ := locate X (by omega)
  refine ⟨List.range T ++ bands (lanes K) (2*(K/D)),?_,?_⟩
  · rw [List.length_append,List.length_range,Nat.add_mul]
    have e := exceptional_bound K L hk
    unfold D; omega
  intro n hn outside
  have min : T ≤ n := by
    by_cases z : n<T
    · exact False.elim (outside (List.mem_append.mpr (.inl (List.mem_range.mpr z))))
    · omega
  obtain ⟨m,_,lower,upper⟩ := locate n (by unfold T at min; omega)
  have big : M ≤ m := by
    by_cases h : M ≤ m
    · exact h
    have := growing (show 1+m ≤ M by omega)
    unfold block at upper; unfold T at min; omega
  have small : m ≤ K := by
    by_cases h : m ≤ K
    · exact h
    have := growing (show 1+K ≤ m by omega)
    unfold block at hi; omega
  refine ⟨m,lower,upper,rule m big n (Nat.le_of_lt upper) lower ?_⟩
  intro x hx
  have lt : x<n := by
    rcases List.mem_cons.mp hx with rfl|h
    · unfold T at min; omega
    · exact of_decide_eq_true (List.mem_filter.mp h).2
  have le : m/D ≤ K/D :=
    (Nat.le_div_iff_mul_le hd).mpr (Nat.le_trans (Nat.div_mul_le_self m D) small)
  by_cases good : x+(2*(m/D)+1) ≤ n
  · exact good
  apply False.elim
  apply outside
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap_of_mem (lane_sub m K small (prefix_sub m n hx))
  exact List.mem_map.mpr ⟨n-(x+1),List.mem_range.mpr (by omega),by omega⟩


/-- Uniform finite exceptional-set bound. B is a common error allowance,
K bounds the quadratic index, and k controls the width of excluded bands. -/
theorem quantitative (r : Nat) (hr : 0 < r) :
    ∃ C : Nat, ∀ K B k : Nat, 1 ≤ B → B^r*(C*block K) ≤ k^r →
      ∃ bad : List Nat,
        bad.length = 19 + g (k+2*B+4) + (2*K+1)*(block k-1) ∧
        ∀ n < block K, n ∉ bad →
          ∃ m, g m ≤ n ∧ n < block m ∧
          ∀ (c : Bool) (js : List Nat), (∀ j ∈ js, 0 < j) →
            (js.length ≤ (eulerDelays m n).length ∧ mistakes c js n ≤ B ↔
              c = false ∧ js.Perm (eulerDelays m n)) := by
  obtain ⟨C,rule⟩ := rigid r hr
  refine ⟨C,?_⟩
  intro K B k pos cost
  let R := k+2*B+4
  let T := 19 + g R
  refine ⟨List.range T ++ bands (lanes K) (block k-1),?_,?_⟩
  · rw [List.length_append,List.length_range,bands_length,lane_count]
  intro n hn outside
  have min : T ≤ n := by
    by_cases z : n<T
    · exact False.elim (outside (List.mem_append.mpr (.inl (List.mem_range.mpr z))))
    · omega
  obtain ⟨m,_,lo,hi⟩ := locate n (by unfold T at min; omega)
  have big : R ≤ m := by
    by_cases h : R ≤ m
    · exact h
    have := growing (show 1+m ≤ R by omega)
    unfold block at hi; unfold T at min; omega
  have small : m ≤ K := by
    by_cases h : m ≤ K
    · exact h
    have := growing (show 1+K ≤ m by omega)
    unfold block at hn; omega
  have gap : spaced m n (block k) := by
    intro x hx
    have lt : x<n := by
      rcases List.mem_cons.mp hx with rfl|h
      · unfold T at min; omega
      · exact of_decide_eq_true (List.mem_filter.mp h).2
    by_cases good : x+block k ≤ n
    · exact good
    apply False.elim
    apply outside
    apply List.mem_append.mpr
    right
    apply List.mem_flatMap_of_mem (lane_sub m K small (prefix_sub m n hx))
    exact List.mem_map.mpr ⟨n-(x+1),List.mem_range.mpr (by omega),by omega⟩
  refine ⟨m,lo,hi,?_⟩
  intro c js hp
  constructor
  · rintro ⟨short,h⟩
    rw [specification] at h
    have up : block m ≤ block K := growing (Nat.add_le_add_left small 1)
    obtain ⟨bit,eq,sub⟩ := rule m k n (by unfold R at big; omega)
      (Nat.le_of_lt hi) lo gap js hp short c.toNat
      (by unfold R at big; omega)
      (Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left h r)
        (Nat.mul_le_mul_left C up)) cost)
    refine ⟨?_,(reorder (List.nodup_cons.mp (prefix_nd m n)).2 sub (Nat.le_of_eq eq)).symm⟩
    cases c
    · rfl
    · exact False.elim ((by decide : (1:Nat)%2 ≠ 0) bit)
  · rintro ⟨rfl,perm⟩
    rw [perm.length_eq,invariant perm,truncated m n (by unfold T at min; omega) (Nat.le_of_lt hi)]
    exact ⟨Nat.le_refl _,pos⟩

end PartitionFilter.Pent
