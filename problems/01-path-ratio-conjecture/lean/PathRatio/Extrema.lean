import PathRatio.Relabel
namespace PathRatio

/- A layout is any permutation of 0 through n. Extrema are witnessed,
   so no conventions about suprema of empty sets enter the theorem. -/
def MinCost (n : Nat) (G : Edges) (a : Nat) :=
  (∃ f, layout n f ∧ cost f G = a) ∧ ∀ f, layout n f → a ≤ cost f G
def MaxCost (n : Nat) (G : Edges) (b : Nat) :=
  (∃ f, layout n f ∧ cost f G = b) ∧ ∀ f, layout n f → cost f G ≤ b

theorem costBound {n G} (s : simple n G) {f} (hf : layout n f) :
    cost f G ≤ n * G.length := by
  induction G with
  | nil => simp
  | cons e l ih =>
    obtain ⟨lt,le⟩ := s.2 e (by simp)
    have h := ih ⟨(List.nodup_cons.mp s.1).2,fun _ m => s.2 _ (List.mem_cons_of_mem _ m)⟩
    have left := layout_le hf (show e.1 ≤ n by omega)
    have right := layout_le hf le
    rw [List.length_cons,Nat.mul_succ,cost_cons]; unfold gap; omega

theorem leastNat (P : Nat → Prop) (a : Nat) (ha : P a) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases smaller : ∃ k, k < a ∧ P k
    · obtain ⟨k,lt,hk⟩ := smaller; exact ih k lt hk
    · exact ⟨a,ha,fun k hk => Nat.le_of_not_gt (fun lt => smaller ⟨k,lt,hk⟩)⟩

theorem extrema_exist {n G} (s : simple n G) : ∃ a b, MinCost n G a ∧ MaxCost n G b := by
  have lid : layout n id := by simp [layout]
  obtain ⟨a,w,l⟩ := leastNat (fun k => ∃ f, layout n f ∧ cost f G = k) _ ⟨id,lid,rfl⟩
  let cap := n*G.length
  obtain ⟨_,⟨h,hh,rfl⟩,u⟩ := leastNat
    (fun k => ∃ f, layout n f ∧ cap - cost f G = k) _ ⟨id,lid,rfl⟩
  refine ⟨a,cost h G,⟨w,fun f hf => l _ ⟨f,hf,rfl⟩⟩,⟨h,hh,rfl⟩,?_⟩
  intro f hf
  have hu := u _ ⟨f,hf,rfl⟩
  have : cost f G ≤ cap := costBound s hf
  omega

/-- For n+1 vertices, max/min ≤ (floor((n+1)^2/2) - 1)/n,
    with equality exactly for a path. Products avoid rounding. -/
theorem extremal_ratio {n G a b} (hn : 0 < n) (s : simple n G) (c : connected n G)
    (lo : MinCost n G a) (hi : MaxCost n G b) :
    0 < a ∧ b*n ≤ peak n*a ∧ (b*n = peak n*a ↔ PathShape n G) := by
  obtain ⟨⟨f,hf,rfl⟩,lower⟩ := lo
  obtain ⟨⟨g,hg,rfl⟩,upper⟩ := hi
  obtain ⟨pos,le,_⟩ := compare_layouts hn s c hf hg
  refine ⟨by omega,le,⟨fun eq => (equality_iff hn s c).mp ⟨_,_,hf,hg,eq⟩,?_⟩⟩
  intro path
  obtain ⟨u,v,hu,hv,eq⟩ := (equality_iff hn s c).mpr path
  have l := Nat.mul_le_mul_left (peak n) (lower u hu)
  have h := Nat.mul_le_mul_right n (upper v hv)
  omega

theorem extremal_attained (n) (hn : 0 < n) :
    simple n (chain n) ∧ connected n (chain n) ∧
    MinCost n (chain n) n ∧ MaxCost n (chain n) (peak n) := by
  obtain ⟨s,c,_,low,f,hf,high⟩ := path_sharp n hn
  have lid : layout n id := by simp [layout]
  refine ⟨s,c,⟨⟨id,lid,low⟩,fun g hg => (compare_layouts hn s c hg hg).1⟩,
      ⟨f,hf,high⟩,?_⟩
  intro g hg
  have le := (path_ratio hn s c hg).2.1
  rw [low] at le
  exact Nat.le_of_mul_le_mul_right le hn
end PathRatio
