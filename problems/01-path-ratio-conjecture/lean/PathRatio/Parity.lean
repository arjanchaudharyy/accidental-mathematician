import PathRatio.Shapes
namespace PathRatio
variable {n : Nat} {G es : Edges} {x y : Nat} {vs : List Nat} {f : Nat → Nat}

def side (n i : Nat) := if 2*i < n then 0 else 1

theorem cross {a b : Nat} (odd : n%2 = 1)
    (tight : 2*gap a b = rad n a + rad n b) :
    side n a + side n b = 1 := by
  unfold side
  unfold rad gap at tight
  split <;> split <;> omega

theorem alternating (p : Spine G x y vs es) (odd : n%2 = 1)
    (tight : 2*cost f es + rad n (f x) + rad n (f y) = 2*total (fun i => rad n (f i)) vs) :
    ∀ (L : List Nat) i R, vs = L ++ i::R → (side n (f x) + L.length)%2 = side n (f i) := by
  induction p with
  | stop a =>
    intro L i R eq
    cases L with
    | nil => simp at eq; rw [eq.1]; simp [side]; split <;> decide
    | cons => simp at eq
  | @step a b c l t h q _ _ ih =>
    have ub := q.upper f n
    have e : 2*gap (f a) (f b) ≤ rad n (f a) + rad n (f b) := by unfold rad gap; omega
    rw [cost_cons,edge_cost,total_cons] at tight
    have flip := cross (a := f a) (b := f b) odd (by omega)
    intro L i R eq
    cases L with
    | nil => simp at eq; rw [eq.1]; simp [side]; split <;> decide
    | cons a' L =>
      rw [List.cons_append] at eq
      have := ih (by omega) L i R (List.cons.inj eq).2
      rw [List.length_cons]; omega

theorem same_half (a b c : Nat) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (odd : n%2 = 1) (h : side n a = side n b) (k : side n a = side n c) :
    5 < rad n a + rad n b + rad n c := by
  unfold side at h k
  unfold rad gap
  split at h <;> split at h <;> split at k <;> try split at k
  all_goals omega

theorem Fork.loss (T : Fork n G) (hf : layout n f) :
    2*cost f G ≤ secondNumer n ∧
    (2*cost f G = secondNumer n → Eligible T.L.length T.R.length) := by
  have inside (i) (m : i ∈ T.L ++ T.hub::T.R) : i ≤ n :=
    Nat.le_of_lt_succ (List.mem_range.mp (T.vertices.mem_iff.mp (List.mem_cons_of_mem _ m)))
  have x := T.path.first
  have y := T.path.last
  have xl := inside _ x
  have yl := inside _ y
  have ll := Nat.le_of_lt_succ (List.mem_range.mp (T.vertices.mem_iff.mp (by simp : T.leaf ∈ _ :: (T.L ++ T.hub::T.R))))
  have fresh := (List.nodup_cons.mp (T.vertices.nodup_iff.mpr List.nodup_range)).1
  have xy : T.x ≠ T.y := by
    have size := T.size
    have left := T.left
    have right := T.right
    have ne : ∀ a b vs es, Spine G a b vs es → 1 < vs.length → a ≠ b := by
      intro a b vs es p
      cases p with
      | stop => simp
      | step _ q out _ => exact fun _ h => out (h.symm ▸ q.last)
    exact ne _ _ _ _ T.path (by simp; omega)
  have ab := fun eq => xy (layout_inj hf xl yl eq)
  have ac := fun eq => fresh ((layout_inj hf xl ll eq) ▸ x)
  have bc := fun eq => fresh ((layout_inj hf yl ll eq) ▸ y)
  have tri := three_radii n _ _ _ ab ac bc
  have ub := T.path.upper f n
  have massEq := permSum (rad n) ((T.vertices.map f).trans hf)
  rw [rad_sum,List.map_cons,total_cons] at massEq
  have e : total (rad n) ((T.L ++ T.hub::T.R).map f) =
      total (fun i => rad n (f i)) (T.L ++ T.hub::T.R) := by simp [total,Function.comp_def]
  rw [e] at massEq
  have hub := layout_le hf (inside T.hub (by simp))
  have rh : rad n (f T.hub) ≤ n := by unfold rad gap; omega
  have extra : 2*gap (f T.hub) (f T.leaf) ≤ rad n (f T.hub) + rad n (f T.leaf) := by
    unfold rad gap; omega
  rw [cost_perm _ T.edges,cost_cons,edge_cost]
  have z := T.size
  have left := T.left
  have right := T.right
  have second : secondNumer n + 5 = (n+1)*(n+1) + n := by
    simp only [secondNumer,Nat.add_mul,Nat.mul_add]; omega
  refine ⟨by omega,fun tight => ?_⟩
  apply Classical.byContradiction
  intro bad
  unfold Eligible at bad
  have odd : n%2 = 1 := by omega
  have cr := cross (a := f T.hub) (b := f T.leaf) odd (by omega)
  have all := alternating (f := f) T.path odd (by omega)
  have ch := all T.L T.hub T.R rfl
  obtain ⟨w,hw⟩ := List.getLast?_eq_some_iff.mp (spine_last T.path)
  have cy := all w T.y [] hw
  have len := congrArg List.length hw
  simp only [List.length_append,List.length_cons,List.length_nil] at len
  have lim : side n (f T.x) ≤ 1 := by unfold side; split <;> decide
  have same := same_half _ _ _ ab ac bc odd (by omega) (by omega)
  have parity : (n+1)*(n+1)%2 = 0 := by rw [Nat.mul_mod,show (n+1)%2 = 0 by omega]
  unfold mass at *
  omega
end PathRatio
