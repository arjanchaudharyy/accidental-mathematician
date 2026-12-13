import PathRatio.Budget

namespace PathRatio

variable {G es t : Edges} {vs : List Nat} {n : Nat} {f : Nat → Nat}

theorem onSpine (p : Spine G 0 n vs es) (s : simple n G) :
    ∀ i ∈ vs, i ≤ n := by
  suffices ∀ x y l r, Spine G x y l r → x ≤ n → ∀ i ∈ l, i ≤ n from
    this _ _ _ _ p (Nat.zero_le _)
  intro x y l r path
  induction path with
  | stop => simp
  | @step a b c v e h _ _ _ ih =>
    intro ha i hi
    have hb := (s.2 _ h).2
    simp only [edge] at hb
    rcases List.mem_cons.mp hi with rfl|m
    · exact ha
    · exact ih (by omega) i m

theorem offSpine (p : Spine G 0 n vs es) (s : simple n G) (perm : G.Perm (es++t)) :
    ∀ e ∈ t, e.1 < e.2 ∧ e.2 ≤ n ∧ ¬ (e.1 ∈ vs ∧ e.2 ∈ vs) := by
  intro e he
  have inG := perm.mem_iff.mpr (List.mem_append.mpr (Or.inr he))
  obtain ⟨lt,le⟩ := s.2 _ inG
  refine ⟨lt,le,fun both => ?_⟩
  have eq : edge e.1 e.2 = e := by
    simp [edge,Nat.min_eq_left (Nat.le_of_lt lt),Nat.max_eq_right (Nat.le_of_lt lt)]
  have m := p.induced _ _ both.1 both.2 (by omega) (by rwa [eq])
  rw [eq] at m
  exact (List.pairwise_append.mp (perm.nodup_iff.mp s.1)).2.2 e m e he rfl

theorem estimate (hn : 0 < n) (s : simple n G) (hf : layout n f)
    (p : Spine G 0 n vs es) (perm : G.Perm (es++t)) :
    2*cost f G ≤ 2*peak n + n*cost id t := by
  have good := offSpine p s perm
  have nd := (List.pairwise_append.mp (perm.nodup_iff.mp s.1)).2.1
  have creditSide (side : Edge → Nat) (which : side = Prod.fst ∨ side = Prod.snd) :=
    credit_bound hf vs p.vertices (onSpine p s) _ (unit_distinct nd side which) (by
      intro i hi
      obtain ⟨e,m,rfl⟩ := List.mem_map.mp hi
      have h := good _ (unit_mem.mp m).1
      rcases which with rfl|rfl <;> omega)
  have hl := creditSide Prod.fst (.inl rfl)
  have hr := creditSide Prod.snd (.inr rfl)
  have upper := p.upper f n
  have extra := extra_bound hf vs t good
  have ne : f 0 ≠ f n := fun h => (Nat.ne_of_gt hn) (layout_inj hf (Nat.zero_le n) (Nat.le_refl n) h).symm
  have ends : 2 ≤ rad n (f 0) + rad n (f n) := by unfold rad gap; omega
  rw [cost_perm f perm,cost_append]
  unfold peak; omega

/-- A graph is a path when its full edge set is precisely a simple
    chain visiting every vertex once. -/
def IsPath (n : Nat) (G : Edges) :=
  ∃ x y vs es, Spine G x y vs es ∧ G.Perm es ∧ vs.Perm (List.range (n+1))

theorem walk_closed {x z : Nat} (w : Walk G x z) (known : x ∈ vs)
    (allE : ∀ e ∈ G, e.1 ∈ vs ∧ e.2 ∈ vs) : z ∈ vs := by
  induction w with
  | stop => exact known
  | @step a b c h _ ih =>
    apply ih
    have pair := allE _ h
    by_cases k : a ≤ b
    · simpa [edge,Nat.max_eq_right k] using pair.2
    · simpa [edge,Nat.min_eq_right (show b ≤ a by omega)] using pair.1

theorem spanning (c : connected n G) (s : simple n G) (p : Spine G 0 n vs es)
    (perm : G.Perm es) : IsPath n G := by
  refine ⟨0,n,vs,es,p,perm,?_⟩
  have sub : ∀ i ∈ List.range (n+1), i ∈ vs := by
    intro i hi
    have le := List.mem_range.mp hi
    exact walk_closed (c 0 (by omega) i (by omega)) p.first
      (fun e m => (p.edges _ (perm.mem_iff.mp m)).2)
  obtain ⟨l,q⟩ := splitOff List.nodup_range sub
  obtain ⟨u,r⟩ := splitOff p.vertices (ys := List.range (n+1))
    (fun i hi => List.mem_range.mpr (Nat.lt_succ_of_le (onSpine p s i hi)))
  have h := q.length_eq
  have k := r.length_eq
  simp only [List.length_append] at h k
  have eq : l = [] := List.length_eq_zero_iff.mp (by omega)
  simpa [eq] using q

theorem ratio_arithmetic {a b d : Nat} (hn : 0 < n)
    (low : n + d ≤ b) (up : 2*a ≤ 2*peak n + n*d) :
    a*n ≤ peak n*b ∧ (a*n = peak n*b → d = 0) := by
  have lo := Nat.mul_le_mul_left (peak n) low
  rw [Nat.mul_add] at lo
  have hi := Nat.mul_le_mul_right n up
  rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 2,
      Nat.mul_right_comm n d n] at hi
  by_cases hd : d = 0
  · subst d; simp only [Nat.mul_zero] at lo hi; omega
  · have strict := Nat.mul_lt_mul_of_pos_right (peak_big n hn) (show 0 < d by omega)
    rw [Nat.mul_assoc 2] at strict; omega

/-- For arbitrary reference labels 0..n, and any rearrangement f,
    compare the two costs. Equality forces a spanning path. -/
theorem path_ratio (hn : 0 < n) (s : simple n G) (c : connected n G) (hf : layout n f) :
    n ≤ cost id G ∧ cost f G * n ≤ peak n * cost id G ∧
    (cost f G * n = peak n * cost id G → IsPath n G) := by
  obtain ⟨l,r,p⟩ := (c 0 (by omega) n (by omega)).inducedPath
  obtain ⟨u,perm⟩ := splitOff p.distinct (ys := G) (fun e m => (p.edges e m).1)
  have low : n + cost id u ≤ cost id G := by
    rw [cost_perm id perm,cost_append]
    have h := p.lower; simp [gap] at h; omega
  have bounds := ratio_arithmetic hn low (estimate hn s hf p perm)
  refine ⟨by omega,bounds.1,fun eq => ?_⟩
  have zero := bounds.2 eq
  have empty : u = [] := by
    cases u with
    | nil => rfl
    | cons a l =>
      have h := (offSpine p s perm a (by simp)).1
      simp [gap] at zero; omega
  exact spanning c s p (by simpa [empty] using perm)
end PathRatio
