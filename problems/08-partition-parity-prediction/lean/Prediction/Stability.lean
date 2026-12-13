import Prediction.HalfPrefix
import Prediction.Optimal

namespace PartitionFilter.Pent
open Ordinary LogD

theorem unique_contribution (xs : List Nat) (nd : xs.Nodup) (f : Series) (n x : Nat)
    (hx : x ∈ xs) (le : x ≤ n) (hit : f (n-x)%2=1)
    (h : ∀ j ∈ xs, j ≤ n → j ≠ x → f (n-j)%2=0) :
    Conv.mask xs f n % 2 = 1 := by
  have zero (ys : List Nat) (a : ∀ j ∈ ys, j ≤ n → f (n-j)%2=0) :
      Conv.mask ys f n % 2 = 0 := by
    induction ys with
    | nil => rfl
    | cons j ys ih =>
      have := ih (fun i hi => a i (List.mem_cons_of_mem _ hi))
      have w := a j (by simp)
      simp only [Conv.mask]; split <;> omega
  induction xs with
  | nil => simp at hx
  | cons j xs ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    simp only [Conv.mask]
    rcases List.mem_cons.mp hx with e|e
    · subst j
      have := zero xs (fun i hi l => h i (List.mem_cons_of_mem _ hi) l
        (by intro eq; subst i; exact ne hi))
      rw [if_pos le]; omega
    · have w := ih tail e (fun i hi => h i (List.mem_cons_of_mem _ hi))
      have a := h j (by simp)
      have b : j ≠ x := by intro eq; subst j; exact ne e
      split <;> omega

def overlap (m d x e : Nat) := decide (e ≠ d ∧ e ≤ d+x ∧ d+x-e ∈ lanes m)

theorem overlap_bound (m d e V : Nat) (hd : d<block m) (he : e<block m)
    (cap : ∀ j, 0<j → j<block m → (divisors (24*j)).length ≤ V)
    (xs : List Nat) (nd : xs.Nodup) (sub : xs ⊆ lanes m)
    (h : ∀ x ∈ xs, overlap m d x e = true) : xs.length ≤ V := by
  by_cases a : d<e
  · refine Nat.le_trans (capacity m (e-d) (by omega) _ nd ?_) (cap _ (by omega) (by omega))
    intro x hx
    obtain ⟨_,l,r⟩ := of_decide_eq_true (h x hx)
    exact ⟨sub hx,by omega,by rwa [show x-(e-d)=d+x-e by omega]⟩
  by_cases b : e=d
  · have z : xs=[] := List.eq_nil_iff_forall_not_mem.mpr
      (fun x hx => (of_decide_eq_true (h x hx)).1 b)
    simp [z]
  let ys := xs.map (fun x => x+(d-e))
  have un : ys.Nodup := by
    unfold ys; rw [List.Nodup,List.pairwise_map]; exact nd.imp (by intro i j h;dsimp;omega)
  rw [← show ys.length=xs.length from List.length_map _]
  refine Nat.le_trans (capacity m (d-e) (by omega) _ un ?_) (cap _ (by omega) (by omega))
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  have l := (of_decide_eq_true (h x hx)).2.2
  exact ⟨by rwa [show x+(d-e)=d+x-e by omega],by omega,by simpa using sub hx⟩

theorem lane_nd (m : Nat) : (lanes m).Nodup := by
  obtain ⟨nd,_,low⟩ := distinct 1 m (by decide)
  exact List.nodup_cons.mpr ⟨fun h => by have a := low 0 h; rw [show g 1=1 by rfl] at a; omega,nd⟩

def good (m d : Nat) (js : List Nat) (x : Nat) :=
  decide (d+x ∈ js ∧ (d=0 ∨ d+x ∉ lanes m))

theorem retained (m d V n : Nat) (top : n ≤ block m) (js xs : List Nat)
    (cap : ∀ j, 0<j → j<block m → (divisors (24*j)).length ≤ V)
    (nd : xs.Nodup) (sub : xs ⊆ lanes m) (bound : ∀ x ∈ xs, d+x<n)
    (hd : d<n) (z : delayed 0 js%2=1) (hit : delayed d js%2=1) :
    xs.length ≤ (xs.filter (good m d js)).length +
      errors 1 0 (output js) (fun _ => 0) n*V := by
  let f : Series := fun i => (delayed i js : Int)
  let ds := supp (n-1) f
  let bad := xs.filter (fun x => !(good m d js x))
  have cnt : bad.length ≤ ds.length*V := by
    apply cover_count bad ds (overlap m d) V
    · intro x hx
      obtain ⟨mem,fail⟩ := List.mem_filter.mp hx
      have lt := bound x mem
      apply Classical.byContradiction
      intro no
      have iso := unique_contribution _ (lane_nd m) f (d+x) x (sub mem) (by omega)
        (by unfold f; rw [Nat.add_sub_cancel];omega) (by
          intro j hj l ne
          by_cases w : f (d+x-j)%2=0
          · exact w
          exfalso; apply no
          exact ⟨d+x-j,mem_supp.mpr ⟨by omega,by omega⟩,
            decide_eq_true ⟨by omega,by omega,by rwa [show d+x-(d+x-j)=j by omega]⟩⟩)
      have eq := (expansion (block m) m (d+x) (by omega) (show d+x < block m by omega) f).trans iso
      unfold f at eq
      rw [Conv.frequency _ _ _ (by omega)] at eq
      have p : d+x ∈ js := by
        by_cases a : d+x ∈ js
        · exact a
        rw [List.count_eq_zero_of_not_mem a] at eq; omega
      have q : d=0 ∨ d+x ∉ lanes m := by
        by_cases a : d=0
        · exact .inl a
        exact .inr (fun l => no ⟨0,mem_supp.mpr ⟨by omega,by unfold f;omega⟩,
          decide_eq_true ⟨by omega,by omega,by simpa using l⟩⟩)
      simp [good,p,q] at fail
    · intro e he
      have l := (mem_supp.mp he).1
      refine overlap_bound m d e V (by omega) (by omega) cap _ ((nd.filter _).filter _) ?_ ?_
      · intro x hx; exact sub (List.mem_filter.mp (List.mem_filter.mp hx).1).1
      · intro x hx; exact (List.mem_filter.mp hx).2
  unfold ds f at cnt
  rw [weight_output,show n-1+1=n by omega] at cnt
  have a : xs ⊆ xs.filter (good m d js) ++ bad := by
    intro x hx
    simp only [bad,List.mem_append,List.mem_filter]
    cases w : good m d js x <;> simp [hx]
  have := length_bound nd a
  rw [List.length_append] at this; omega

theorem lane_sub (k m : Nat) (h : k ≤ m) : lanes k ⊆ lanes m := by
  have aux (a : Nat) : pairs a k ⊆ pairs a m := by
    induction k generalizing a m with
    | zero => simp [pairs]
    | succ k ih =>
      cases m with
      | zero => omega
      | succ m =>
        intro x hx
        simp only [pairs,List.mem_cons] at hx ⊢
        exact hx.imp_right (fun w => w.imp_right (fun z => ih m (by omega) _ z))
  intro x hx
  exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (fun z => aux 1 z))

theorem last_lane (m x : Nat) (hx : x ∈ lanes m) : x+2*m < block m := by
  have aux (k t : Nat) (hk : 0 < k) (a : x ∈ pairs k t) :
      x+2*(k+t-1) < g (k+t) := by
    induction t generalizing k with
    | zero => simp [pairs] at a
    | succ t ih =>
      simp only [pairs,List.mem_cons] at a
      rw [show k+(t+1)=k+1+t by omega]
      have up : g k+k+2*(k+1+t-1) < g (k+1+t) := by
        clear a ih
        induction t with
        | zero => rw [Nat.add_zero,g]; omega
        | succ t ht => rw [← Nat.add_assoc,g]; omega
      rcases a with rfl|rfl|l
      · omega
      · omega
      · exact ih _ (by omega) l
  unfold block
  rcases List.mem_cons.mp hx with rfl|h
  · have := blocks m; omega
  · have := aux 1 m (by decide) h; omega

def eulerDelays (m n : Nat) := (pairs 1 m).filter (fun j => decide (j<n))

def spaced (m n w : Nat) : Prop := ∀ x ∈ 0 :: eulerDelays m n, x+w ≤ n

theorem prefix_sub (m n : Nat) : 0 :: eulerDelays m n ⊆ lanes m := by
  intro x hx
  exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (fun h => (List.mem_filter.mp h).1))

theorem prefix_nd (m n : Nat) : (0 :: eulerDelays m n).Nodup := by
  have h := List.nodup_cons.mp (lane_nd m)
  exact List.nodup_cons.mpr ⟨fun w => h.1 (List.mem_filter.mp w).1,h.2.filter _⟩

/-- Any positive mistake must lie in the final block k minus one positions. -/
theorem localization (m k V n : Nat) (top : n ≤ block m) (js : List Nat)
    (cap : ∀ j, 0<j → j<block m → (divisors (24*j)).length ≤ V)
    (small : k ≤ m) (positive : 0<n)
    (z : delayed 0 js%2=1)
    (budget : errors 1 0 (output js) (fun _ => 0) n*V ≤ k)
    (length : js.length ≤ (0::eulerDelays m n).length) :
    ∀ d, 0<d → d+block k ≤ n → delayed d js%2=0 := by
  intro d pd ld
  have pos : 0 < block k := by unfold block; have := blocks k; omega
  by_cases h : delayed d js%2=0
  · exact h
  let A := (0::eulerDelays m n).filter (good m 0 js)
  let B := (lanes k).filter (good m d js)
  let C := B.map (fun x => d+x)
  have a : (0::eulerDelays m n).length ≤ A.length+k := by
    have w := retained m 0 V n top js (0::eulerDelays m n) cap (prefix_nd m n) (prefix_sub m n)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl|h
        · omega
        · have : x<n := of_decide_eq_true (List.mem_filter.mp h).2
          omega) (by omega) z z
    exact Nat.le_trans w (Nat.add_le_add_left budget _)
  have b : 2*k+1 ≤ C.length+k := by
    have w := retained m d V n top js (lanes k) cap (lane_nd k) (lane_sub k m small)
      (fun x hx => by have l : x<block k := (roots k x hx).1;omega) (by omega) z (by omega)
    rw [lane_count] at w
    unfold C; rw [List.length_map]
    exact Nat.le_trans w (Nat.add_le_add_left budget _)
  have nd : (A++C).Nodup := by
    rw [List.Nodup,List.pairwise_append]
    refine ⟨(prefix_nd m n).filter _,?_,?_⟩
    · unfold C; rw [List.pairwise_map]
      exact ((lane_nd k).filter _).imp (by intro i j p;dsimp;omega)
    · intro x hx y hy eq
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
      have p := (of_decide_eq_true (List.mem_filter.mp hi).2).2
      exact (p.resolve_left (by omega)) (prefix_sub m n (eq ▸ (List.mem_filter.mp hx).1))
  have sub : A++C ⊆ js := by
    intro x hx
    rcases List.mem_append.mp hx with l|l
    · have p := (of_decide_eq_true (List.mem_filter.mp l).2).1
      simpa using p
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp l
      exact (of_decide_eq_true (List.mem_filter.mp hi).2).1
  have := length_bound nd sub
  rw [List.length_append] at this; omega

theorem stability (m k V n : Nat) (top : n ≤ block m) (js : List Nat)
    (cap : ∀ j, 0<j → j<block m → (divisors (24*j)).length ≤ V)
    (small : k ≤ m) (gap : spaced m n (block k))
    (z : delayed 0 js%2=1)
    (budget : errors 1 0 (output js) (fun _ => 0) n*V ≤ k)
    (length : js.length ≤ (0::eulerDelays m n).length) : 0 :: eulerDelays m n ⊆ js := by
  have z0 := gap 0 (List.mem_cons_self ..)
  have pos : 0 < block k := by unfold block; have := blocks k; omega
  have no := localization m k V n top js cap small (by omega) z budget length
  intro x hx
  have lt := gap x hx
  let f : Series := fun i => (delayed i js : Int)
  have h := unique_contribution _ (lane_nd m) f x x (prefix_sub m n hx) (Nat.le_refl _)
    (by unfold f;rw [Nat.sub_self];omega) (by
      intro j _ l ne
      have := no (x-j) (by omega) (by omega)
      unfold f; omega)
  have e := (expansion (block m) m x (by omega) (show x < block m by omega) f).trans h
  unfold f at e
  rw [Conv.frequency _ _ _ (by omega)] at e
  by_cases w : x ∈ js
  · exact w
  rw [List.count_eq_zero_of_not_mem w] at e; omega

/-- A uniform gap in the error count for every competing affine rule. -/
theorem rigid (r : Nat) (hr : 0 < r) :
    ∃ C : Nat, ∀ m k n : Nat, k ≤ m → n ≤ block m → g m ≤ n → spaced m n (block k) →
      ∀ js : List Nat, (∀ j ∈ js, 0<j) → js.length ≤ (eulerDelays m n).length →
      ∀ c : Nat, let A := errors 1 0 (output (0::js)) (fun _ => c) n
                 2*A+3 < m → A^r*(C*block m) ≤ k^r →
                 c%2=0 ∧ js.length=(eulerDelays m n).length ∧ eulerDelays m n ⊆ js := by
  obtain ⟨C,bnd⟩ := maximum r hr
  refine ⟨C,?_⟩
  intro m k n small top lower gap js hp len c A low cost
  have eq (n : Nat) : errors 1 0 (output (0::js)) (fun _ => c) n =
      errors 1 0 (output (0::js)) (fun _ => c%2) n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [errors,ih,Nat.mod_mod]
  have u : c%2=0 := by
    by_cases w : c%2=0
    · exact w
    have pos : 0 < block k := by unfold block; have := blocks k; omega
    have prev : g (1+(m-1)) ≤ n := by
      rw [show 1+(m-1)=m by omega]
      exact lower
    have size : (eulerDelays m n).length ≤ 2*m := Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (distinct 1 m (by decide)).2.1)
    have e := flip_exact (m-1) n prev js
    rw [show m-1+1=m by omega] at e
    have z := Nat.mul_le_mul_right A (show 2*(m-1)+1 ≤ m*2 by omega)
    have v := Nat.mul_le_mul_left m (show 2*A+3 ≤ m by omega)
    rw [Nat.mul_add,Nat.mul_comm m 3,← Nat.mul_assoc] at v
    unfold A at low z v
    rw [eq,show c%2=1 by omega] at low z v; omega
  obtain ⟨V,le,cap⟩ := bnd (block m)
  have bu : A*V ≤ k := by
    have h : (A*V)^r ≤ k^r := by
      rw [Nat.mul_pow]; exact Nat.le_trans (Nat.mul_le_mul_left _ le) cost
    exact Nat.le_of_not_lt (fun l => Nat.not_le_of_lt (Nat.pow_lt_pow_left l (Nat.ne_of_gt hr)) h)
  unfold A at bu
  rw [eq,u] at bu
  have zero : delayed 0 (0::js)%2=1 := by
    have e : (delayed 0 (0::js) : Int)=1 := Conv.frequency_zero js 0 hp
    omega
  have sub := stability m k V n top (0::js) cap small gap zero bu (by simp;omega)
  have w := length_bound (prefix_nd m n) sub
  simp only [List.length_cons] at w
  refine ⟨u,by omega,?_⟩
  intro x hx
  have l := (distinct 1 m (by decide)).2.2 x (List.mem_filter.mp hx).1
  rw [show g 1=1 by rfl] at l
  exact (List.mem_cons.mp (sub (List.mem_cons_of_mem _ hx))).resolve_left (by omega)

end PartitionFilter.Pent

namespace PartitionFilter.Pent
open Ordinary

/-- One step past the endpoint, a second mistake can save a delay. -/
theorem boundary (m : Nat) :
    countOdd (pairs 1 m) (block m + 1) = 2 ∧
    ∀ js : List Nat, (∀ j ∈ js, 0<j) → countOdd js (block m + 1) ≤ 1 →
      2*m+1 ≤ js.length := by
  have forced (js : List Nat) (hp : ∀ j ∈ js, 0<j)
      (a : countOdd js (block m + 1) ≤ 1) : 2*m+1 ≤ js.length := by
    have bigger : block m + 1 < g (1+(m+1)) := by
      unfold block; rw [← Nat.add_assoc 1 m,g]; omega
    have sub := forces m _ bigger js hp a
    have next_mem (k t : Nat) : g (k+t) ∈ pairs k (t+1) := by
      induction t generalizing k with
      | zero => simp [pairs]
      | succ t ih =>
        rw [show k+(t+1)=k+1+t by omega,pairs]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih _))
    have old : (block m :: pairs 1 m) ⊆ js := by
      intro x hx
      apply sub
      apply List.mem_filter.mpr
      rcases List.mem_cons.mp hx with rfl|h
      · exact ⟨next_mem 1 m,by simp⟩
      · have w := last_lane m x (List.mem_cons_of_mem _ h)
        have l := (distinct 1 m (by decide)).2.2 x h
        rw [show g 1=1 by rfl] at l
        have u := lane_sub m (m+1) (by omega) (List.mem_cons_of_mem 0 h)
        exact ⟨(List.mem_cons.mp u).resolve_left (by omega),decide_eq_true (by omega)⟩
    have nd : (block m :: pairs 1 m).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,(distinct 1 m (by decide)).1⟩
      intro h
      have := last_lane m _ (List.mem_cons_of_mem _ h)
      omega
    have := LogD.length_bound nd old
    rwa [List.length_cons,(distinct 1 m (by decide)).2.1] at this
  refine ⟨?_,forced⟩
  have a := distinct 1 m (by decide)
  have w := forced (pairs 1 m) a.2.2
  rw [a.2.1] at w
  unfold countOdd block at *
  rw [errors,one_attained] at w ⊢
  split at w <;> split <;> first | contradiction | omega
end PartitionFilter.Pent
namespace PartitionFilter.Pent
open Ordinary
private theorem floorSq (m : Nat) : ∃ k, k*k ≤ m ∧ m < (k+1)*(k+1) := by
  induction m with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ m ih =>
    obtain ⟨k,a,b⟩ := ih
    by_cases h : m+1 < (k+1)*(k+1)
    · exact ⟨k,by omega,h⟩
    · refine ⟨k+1,by omega,?_⟩
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at b ⊢
      omega

theorem eventual (t D : Nat) (hd : 0 < D) :
    ∃ M : Nat, ∀ m ≥ M, ∀ n ≤ block m, g m ≤ n → spaced m n (2*(m/D)+1) →
      ∀ js : List Nat, (∀ j ∈ js, 0<j) → js.length ≤ (eulerDelays m n).length →
      ∀ c : Nat, let A := errors 1 0 (output (0::js)) (fun _ => c) n
                 A^(4*(t+1)) ≤ (block m)^t →
                 c%2=0 ∧ js.length=(eulerDelays m n).length ∧ eulerDelays m n ⊆ js := by
  let u := 2*(t+1)
  obtain ⟨C,rule⟩ := rigid (4*u) (by unfold u; omega)
  let R := 5*((4*D)*(4*D))
  refine ⟨36*D+(C+1)*R^u,?_⟩
  intro m hm n top lower margin js hp len c A h
  obtain ⟨k,a,b⟩ := floorSq (m/D)
  have div := Nat.le_div_iff_mul_le hd |>.mpr (show 36*D ≤ m by omega)
  have large : 6 ≤ k := by
    by_cases e : 6 ≤ k
    · exact e
    have z := Nat.mul_le_mul (show k+1 ≤ 6 by omega) (show k+1 ≤ 6 by omega)
    omega
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at b
  have dm := Nat.div_le_self m D
  have sk := Nat.mul_le_mul_right k large
  have sm := Nat.mul_le_mul_right m (show 1 ≤ m by omega)
  rw [Nat.one_mul] at sm
  have x := blocks m
  have y := blocks k
  let N := block m
  change 2*N = _ at x
  change 2*block k = _ at y
  have big : (C+1)*R^u ≤ N := by omega
  have upper : N ≤ R*k^4 := by
    have q : m ≤ (4*D)*(k*k) := by
      have hq : m/D < 4*(k*k) := by omega
      have hh := (Nat.div_lt_iff_lt_mul hd).mp hq
      rw [Nat.mul_right_comm] at hh
      exact Nat.le_of_lt hh
    have w := Nat.mul_le_mul q q
    rw [Nat.mul_mul_mul_comm (4*D) (k*k) (4*D) (k*k)] at w
    rw [show k^4 = (k*k)*(k*k) by rw [show 4=2*2 by decide,Nat.pow_mul,Nat.pow_two,Nat.pow_two]]
    unfold R; rw [Nat.mul_assoc 5]; omega
  have cost : A^(4*u)*((C+1)*N) ≤ k^(4*u) := by
    apply Nat.le_of_mul_le_mul_right (c:=R^u) _ (Nat.pow_pos (by unfold R; exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (by decide) hd) (Nat.mul_pos (by decide) hd))))
    calc
      _ = (A^(4*(t+1)))^2 * N * ((C+1)*R^u) := by
        rw [← Nat.pow_mul, show 4*(t+1)*2=4*u by unfold u; omega]
        ac_rfl
      _ ≤ (N^t)^2 * N * N := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)) big
      _ = N^u := by rw [← Nat.pow_mul,show u=t*2+1+1 by unfold u; omega,Nat.pow_succ,Nat.pow_succ]
      _ ≤ (R*k^4)^u := Nat.pow_le_pow_left upper _
      _ = _ := by rw [Nat.mul_pow,Nat.pow_mul k 4 u,Nat.mul_comm]
  have low : A ≤ k := by
    have w := Nat.mul_le_mul_left (A^(4*u)) (Nat.mul_pos (Nat.succ_pos C) (show 0<N by omega))
    rw [Nat.mul_one] at w
    exact Nat.le_of_not_lt (fun l => Nat.not_le_of_lt (Nat.pow_lt_pow_left l (by unfold u; omega)) (Nat.le_trans w cost))
  exact rule m k n (by omega) top lower (fun x hx => by have := margin x hx;omega) js hp len c (by omega)
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right N (Nat.le_succ C))) cost)
end PartitionFilter.Pent
