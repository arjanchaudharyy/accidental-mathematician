import Prediction.PredictionGap
import Prediction.Weight
import Prediction.SquareCount
import Prediction.CoverCount
import Prediction.Rate
import Prediction.DivBound

namespace PartitionFilter.LogD
open Ordinary

def wt (b : Nat) (f : Series) := (supp b f).length

theorem cleared_weight (b : Nat) (f : Series) :
    let B := euler b f
    let H := mul f B
    let W := wt b f * wt b B
    wt b (mul (mul H H) (sums b)) ≤ 2*W*W := by
  let B := euler b f
  let H := mul f B
  let W := wt b f * wt b B
  have h : wt b H ≤ W := mul_support _ _ _
  have x : wt b (mul (deriv f) B) ≤ W :=
    Nat.le_trans (mul_support _ _ _) (Nat.mul_le_mul_right _ (deriv_support _ _))
  have y : wt b (mul (deriv B) f) ≤ W := by
    unfold W
    rw [Nat.mul_comm]
    exact Nat.le_trans (mul_support _ _ _) (Nat.mul_le_mul_right _ (deriv_support _ _))
  have eq := congrArg (fun z => mul z H) (clear b f)
  dsimp only at eq
  rw [plus,comm (mul H (sums b)) H,← assoc H H] at eq
  have c : wt b (mul (mul H H) (sums b)) ≤
      wt b (mul (mul (deriv f) B) H) + wt b (mul (mul (deriv B) f) H) := by
    unfold wt
    rw [← List.length_append]
    apply length_bound (supp_nodup _ _)
    intro i hi
    rw [List.mem_append,mem_supp,mem_supp]
    rw [mem_supp] at hi
    have q := congrFun eq i
    change mul (mul (deriv f) B) H i = mul (mul (deriv B) f) H i + mul (mul H H) (sums b) i at q
    omega
  have l := Nat.le_trans (mul_support b (mul (deriv f) B) H) (Nat.mul_le_mul x h)
  have r := Nat.le_trans (mul_support b (mul (deriv B) f) H) (Nat.mul_le_mul y h)
  change wt b (mul (mul H H) (sums b)) ≤ 2*W*W
  rw [Nat.mul_assoc]
  exact Nat.le_trans c (by rw [Nat.two_mul]; exact Nat.add_le_add l r)

def rel (k i : Nat) := decide (0<i ∧ i<k*k ∧ sigma (k*k-i)%2=1)

theorem need (H : Series) (b k : Nat) (zero : H 0 = 1)
    (ho : k%2=1) (hb : k*k ≤ b) (miss : k*k ∉ supp b (mul (mul H H) (sums b))) :
    ∃ i ∈ supp b (mul H H), rel k i = true := by
  have pk : 0 < k*k := Nat.mul_pos (by omega) (by omega)
  apply Classical.byContradiction
  intro no
  apply miss
  apply mem_supp.mpr
  refine ⟨hb,?_⟩
  apply Eq.trans (mul_tail_even _ _ _ ?_)
  · rw [sums_sigma _ _ hb,if_neg (by omega : k*k ≠ 0)]
    exact isolated_term _ (by simp [mul,zero]) k ho
  · intro i hi le
    rw [sums_sigma _ _ (by omega),Int.mul_emod]
    split
    · simp
    · rename_i e
      by_cases h : mul H H i%2=1
      · have a : sigma (k*k-i)%2 ≠ 1 := fun z =>
          no ⟨i,mem_supp.mpr ⟨by omega,h⟩,decide_eq_true (show 0<i ∧ i<k*k ∧ sigma (k*k-i)%2=1 from ⟨hi,by omega,z⟩)⟩
        have y : (sigma (k*k-i) : Int)%2 = 0 := by omega
        simp [y]
      · have y : mul H H i%2=0 := by omega
        simp [y]

theorem cover (b t V : Nat) (H : Series) (zero : H 0=1)
    (big : (2*t)*(2*t) ≤ b) (cap : ∀ i, 0<i → i≤b → (divisors i).length ≤ V) :
    t ≤ wt b (mul (mul H H) (sums b)) + wt b H * V := by
  let bad := supp b (mul (mul H H) (sums b))
  let ks := (oddsTo t).filter (fun k => decide (k*k ∉ bad))
  have odd (k : Nat) (hk : k ∈ ks) : k%2=1 ∧ k*k ≤ b := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hk).1
    rw [List.mem_range] at hi
    exact ⟨by omega,Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) big⟩
  have e := exceptional_count _ bad (oddsTo_nodup t)
  have c : ks.length ≤ (supp b (mul H H)).length * V := by
    apply cover_count _ _ rel
    · intro k hk
      exact need H b k zero (odd k hk).1 (odd k hk).2 (of_decide_eq_true (List.mem_filter.mp hk).2)
    · intro i hi
      obtain ⟨le,v⟩ := mem_supp.mp hi
      by_cases iz : i=0
      · subst i
        have empty : ks.filter (fun k => rel k 0) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro k; simp [rel]
        rw [empty]; simp
      have ev : i%2=0 := by
        have := square_even H i
        omega
      refine Nat.le_trans (square_count i (by omega) ev _ ((oddsTo_nodup t).filter _ |>.filter _) ?_) (cap i (by omega) le)
      intro k hk
      obtain ⟨h1,h2⟩ := List.mem_filter.mp hk
      exact ⟨(odd k h1).1,(of_decide_eq_true h2).2⟩
  have a := Nat.le_trans c (Nat.mul_le_mul_right V (square_support b H))
  have u : (oddsTo t).length=t := by simp [oddsTo]
  rw [u] at e
  exact Nat.le_trans e (Nat.add_le_add_left a _)

theorem max_divs (b C : Nat) (h : ∀ i : Nat, 0<i → (divisors i).length^4 ≤ C*i) :
    ∃ V, V^4 ≤ C*b ∧ ∀ i, 0<i → i≤b → (divisors i).length ≤ V := by
  induction b with
  | zero => exact ⟨0,by simp,by intros; omega⟩
  | succ b ih =>
    obtain ⟨V,hv,hc⟩ := ih
    refine ⟨max V (divisors (b+1)).length,?_,?_⟩
    · have := h (b+1) (by omega)
      have p : C*b ≤ C*(b+1) := Nat.mul_le_mul_left C (Nat.le_succ b)
      rw [Nat.max_def]; split <;> omega
    · intro i hi le
      by_cases e : i=b+1
      · subst i; omega
      · have := hc i hi (by omega)
        omega

theorem power_law :
    ∃ K : Nat, ∀ t : Nat, 0<t → ∀ f : Series, f 0 = 1 →
      let b := (2*t)*(2*t)
      t ≤ K*(wt b f * wt b (euler b f))^2 := by
  obtain ⟨C,hc⟩ := divisor_bound
  refine ⟨4*C+8,?_⟩
  intro t ht f z
  let b := (2*t)*(2*t)
  obtain ⟨V,hv,m⟩ := max_divs b C hc
  have eb (j : Nat) (g : Series) : euler j g 0 = g 0 := by
    induction j generalizing g with
    | zero => rfl
    | succ j ih => rw [euler,ih]; simp [strip]
  have q := cover b t V (mul f (euler b f)) (by simp [mul,eb,z]) (Nat.le_refl _) m
  exact rate t _ V C ht (Nat.le_trans q (Nat.add_le_add (cleared_weight b f)
    (Nat.mul_le_mul_right V (mul_support b f (euler b f))))) hv
end PartitionFilter.LogD
