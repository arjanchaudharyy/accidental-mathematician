import Prediction.Pentagonal
import Prediction.UniformPrediction

namespace PartitionFilter.Pent
open Ordinary LogD

def lanes (m : Nat) := 0 :: pairs 1 m

theorem roots (m x : Nat) (hx : x ∈ lanes m) :
    x < g (1+m) ∧ ∃ a : Nat, a*a = 24*x+1 := by
  have aux (k t : Nat) (hk : 0 < k) (h : x ∈ pairs k t) :
      x < g (k+t) ∧ ∃ a : Nat, a*a = 24*x+1 := by
    induction t generalizing k with
    | zero => simp [pairs] at h
    | succ t ih =>
      rw [show k+(t+1)=k+1+t by omega]
      have up : g k + k < g (k+1+t) := by
        clear h ih
        induction t with
        | zero => rw [Nat.add_zero,g]; omega
        | succ t ht => rw [← Nat.add_assoc,g]; omega
      have e := formula k
      simp only [pairs,List.mem_cons] at h
      rcases h with rfl|rfl|h
      · refine ⟨by omega,6*k-1,?_⟩
        have w : (6*k-1+1)*(6*k-1+1) = 36*(k*k) := by
          rw [show 6*k-1+1=6*k by omega,Nat.mul_mul_mul_comm]
        rw [Nat.succ_mul (6*k-1),Nat.mul_succ (6*k-1)] at w
        omega
      · refine ⟨by omega,6*k+1,?_⟩
        rw [Nat.succ_mul (6*k),Nat.mul_succ (6*k),Nat.mul_mul_mul_comm 6 k 6 k]
        omega
      · exact ih _ (by omega) h
  rcases List.mem_cons.mp hx with rfl|h
  · rw [Nat.add_comm 1,g]
    exact ⟨by omega,1,rfl⟩
  · exact aux 1 m (by decide) h

theorem collision (d : Nat) (xs ds : List Nat) (nd : xs.Nodup)
    (ok : ∀ x ∈ xs, ∃ a b : Nat, b<a ∧ a*a=24*x+1 ∧ a-b ∈ ds ∧
      24*d=(a-b)*(a+b)) : xs.length ≤ ds.length := by
  induction xs generalizing ds with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨nx,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨a,b,hb,ha,mem,fac⟩ := ok x (by simp)
    have bound := ih (ds.erase (a-b)) tail (by
      intro y hy
      obtain ⟨u,v,hv,hu,mem',fac'⟩ := ok y (List.mem_cons_of_mem _ hy)
      have ne : u-v ≠ a-b := by
        intro h
        rw [h] at fac'
        have eq := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a-b) (fac.symm.trans fac')
        rw [show u=a by omega] at hu
        exact nx ((by omega : y=x) ▸ hy)
      exact ⟨u,v,hv,hu,(List.mem_erase_of_ne ne).mpr mem',fac'⟩)
    have := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem] at bound
    rw [List.length_cons]; omega

theorem capacity (m d : Nat) (hd : 0 < d) (xs : List Nat) (nd : xs.Nodup)
    (h : ∀ x ∈ xs, x ∈ lanes m ∧ d ≤ x ∧ x-d ∈ lanes m) :
    xs.length ≤ (divisors (24*d)).length := by
  apply collision d _ _ nd
  intro x hx
  obtain ⟨hx',le,hj⟩ := h x hx
  obtain ⟨a,ha⟩ := (roots m x hx').2
  obtain ⟨b,hb⟩ := (roots m _ hj).2
  have lt : b<a := by
    by_cases w : a ≤ b
    · have := Nat.mul_le_mul w w; omega
    · omega
  have fac : 24*d=(a-b)*(a+b) := by
    rw [Nat.sub_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm b a]; omega
  have dvd : a-b ∣ 24*d := ⟨a+b,fac⟩
  exact ⟨a,b,lt,ha,List.mem_filter.mpr ⟨List.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) dvd)),decide_eq_true dvd⟩,fac⟩

theorem isolated (xs : List Nat) (nd : xs.Nodup) (f : Series) (n : Nat)
    (z : f 0 = 1) (h : ∀ j ∈ xs, j<n → f (n-j)%2=0) :
    Conv.mask xs f n % 2 = if n ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp [Conv.mask]
  | cons j xs ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    have a := ih tail (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [Conv.mask,List.mem_cons]
    by_cases e : n=j
    · subst n; simp [z,ne] at a ⊢; omega
    · by_cases lt : j<n
      · have := h j (by simp) lt
        rw [if_pos (by omega : j ≤ n)]
        simp only [e,false_or]; omega
      · rw [if_neg (by omega : ¬ j ≤ n)]; simp [a,e]

theorem coverage (m b V : Nat) (hb : b+1=g (1+m))
    (cap : ∀ d, 0<d → d ≤ b → (divisors (24*d)).length ≤ V)
    (f : Series) (z : f 0 = 1) :
    2*m+1 ≤ wt b (euler b f) + (wt b f - 1)*V := by
  obtain ⟨nd,len,low⟩ := distinct 1 m (by decide)
  have nl : (lanes m).Nodup := List.nodup_cons.mpr ⟨fun h => by
    have w := low 0 h; rw [show g 1=1 by rfl] at w; omega,nd⟩
  let bad := supp b (euler b f)
  let xs := (lanes m).filter (fun x => decide (x ∉ bad))
  let ds := (supp b f).erase 0
  let R := fun x d : Nat => decide (d ≤ x ∧ x-d ∈ lanes m)
  have need (x : Nat) (hx : x ∈ xs) : ∃ d ∈ ds, R x d = true := by
    obtain ⟨mem,out⟩ := List.mem_filter.mp hx
    have lt := (roots m x mem).1
    have le : x ≤ b := by omega
    apply Classical.byContradiction
    intro no
    have iso := isolated _ nl f x z (by
      intro j hj jl
      by_cases bit : f (x-j)%2=0
      · exact bit
      · exfalso
        apply no
        refine ⟨x-j,(List.mem_erase_of_ne (by omega : x-j ≠ 0)).mpr
          (mem_supp.mpr ⟨by omega,by omega⟩),decide_eq_true ⟨by omega,?_⟩⟩
        rwa [show x-(x-j)=j by omega])
    exact (of_decide_eq_true out) (mem_supp.mpr ⟨le,(expansion b m x le lt f).trans
      (iso.trans (if_pos mem))⟩)
  have each (d : Nat) (hd : d ∈ ds) : (xs.filter (fun x => R x d)).length ≤ V := by
    have dn : d ≠ 0 := by
      intro eq; subst d; exact (List.Nodup.not_mem_erase (supp_nodup _ _)) hd
    have le := (mem_supp.mp (List.mem_of_mem_erase hd)).1
    refine Nat.le_trans (capacity m d (by omega) _ ((nl.filter _).filter _) ?_) (cap d (by omega) le)
    intro x hx
    obtain ⟨a,c⟩ := List.mem_filter.mp hx
    exact ⟨(List.mem_filter.mp a).1,of_decide_eq_true c⟩
  have cnt := cover_count xs ds R V need each
  have all : (lanes m).length ≤ (bad ++ xs).length := by
    apply length_bound nl
    intro x hx
    by_cases h : x ∈ bad
    · exact List.mem_append.mpr (.inl h)
    · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨hx,decide_eq_true h⟩))
  rw [lanes,List.length_cons,len,List.length_append] at all
  unfold ds at cnt
  rw [List.length_erase_of_mem (mem_supp.mpr ⟨Nat.zero_le b,by simp [z]⟩ : 0 ∈ supp b f)] at cnt
  exact Nat.le_trans all (Nat.add_le_add_left cnt _)

theorem odd_exact (m n V : Nat) (hn : g (1+m) ≤ n)
    (cap : ∀ d, 0<d → d<n → (divisors (24*d)).length ≤ V)
    (js : List Nat) (hp : ∀ j ∈ js, 0 < j) :
    2*m ≤ js.length + (countOdd js n - 1)*V := by
  let b := g (1+m)-1
  have e : b+1=g (1+m) := by unfold b; rw [Nat.add_comm 1,g]; omega
  let f : Series := fun i => (delayed i (0::js) : Int)
  have h := coverage m b V e (fun d pos le => cap d pos (by omega)) f
    (Conv.frequency_zero js 0 hp)
  have u : wt b (euler b f) ≤ js.length+1 := weight_euler b (0::js)
  have a : wt b f ≤ countOdd js n := by
    unfold wt f
    rw [weight_output]
    exact mono _ _ _ _ (by omega)
  have := Nat.mul_le_mul_right V (Nat.sub_le_sub_right a 1)
  omega

theorem periodic_exact (m n V : Nat) (hn : g (1+m) ≤ n)
    (cap : ∀ d, 0<d → d<n → (divisors (24*d)).length ≤ V)
    (js : List Nat) (hp : ∀ j ∈ js, 0 < j) (T : Nat) (u : Nat → Nat)
    (ht : 0<T) (hu : ∀ i, u (i+T)%2 = u i%2) :
    2*m+1 ≤ 2*(js.length+1) + (T-1+2*errors 1 0 (output (0::js)) u n)*V := by
  let ls := js ++ (0::js).map (fun j => j+T)
  have ok : ∀ j ∈ ls, 0 < j := by
    intro j hj
    rcases List.mem_append.mp hj with h|h
    · exact hp _ h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      omega
  have a := odd_exact m n V hn cap ls ok
  have h : countOdd ls n ≤ T+2*errors 1 0 (output (0::js)) u n :=
    filter_loss 1 0 T n (0::js) u (Nat.one_dvd _) hu
  have x := Nat.mul_le_mul_right V (show countOdd ls n - 1 ≤
    T-1+2*errors 1 0 (output (0::js)) u n by omega)
  simp only [ls,List.length_append,List.length_map,List.length_cons] at a x
  omega

theorem maximum (r : Nat) (hr : 0<r) :
    ∃ C : Nat, ∀ n : Nat, ∃ V : Nat, V^r ≤ C*n ∧
      ∀ d, 0<d → d<n → (divisors (24*d)).length ≤ V := by
  obtain ⟨C,h⟩ := divisor_power r hr
  refine ⟨C*24,?_⟩
  intro n
  induction n with
  | zero => exact ⟨0,by simp [Nat.zero_pow hr],by intros; omega⟩
  | succ n ih =>
    obtain ⟨V,le,cap⟩ := ih
    have up := Nat.le_trans le (Nat.mul_le_mul_left (C*24) (Nat.le_succ n))
    by_cases e : n=0
    · exact ⟨V,up,by intros; omega⟩
    let w := (divisors (24*n)).length
    have a : w^r ≤ C*24*(n+1) := by
      rw [Nat.mul_assoc]
      exact Nat.le_trans (h _ (by omega)) (Nat.mul_le_mul_left C (by omega))
    refine ⟨max V w,by cases Nat.le_total V w with
      | inl l => rwa [Nat.max_eq_right l]
      | inr l => rwa [Nat.max_eq_left l],?_⟩
    intro d hd dl
    by_cases eq : d=n
    · subst d; exact Nat.le_max_right _ _
    · exact Nat.le_trans (cap _ hd (by omega)) (Nat.le_max_left _ _)

/-- Arbitrarily close to exponent one half, uniformly in the actual lags. -/
theorem affine_power (r : Nat) (hr : 0<r) :
    ∃ C : Nat, ∀ m n : Nat, g (1+m) ≤ n →
      ∀ js : List Nat, (∀ j ∈ js, 0 < j) → ∀ c : Nat,
      (2*m+1-2*(js.length+1))^r ≤
        (2*errors 1 0 (output (0::js)) (fun _ => c) n)^r * (C*n) := by
  obtain ⟨C,h⟩ := maximum r hr
  refine ⟨C,?_⟩
  intro m n hn js hp c
  obtain ⟨V,le,cap⟩ := h n
  have a := periodic_exact m n V hn cap js hp 1 (fun _ => c) (by decide) (fun _ => rfl)
  simp only [Nat.sub_self,Nat.zero_add] at a
  have w := Nat.pow_le_pow_left (Nat.sub_le_iff_le_add'.mpr a) r
  rw [Nat.mul_pow] at w
  exact Nat.le_trans w (Nat.mul_le_mul_left _ le)

end PartitionFilter.Pent
