import PathRatio.Parity
namespace PathRatio
variable {n : Nat} {G : Edges} {f : Nat → Nat}

theorem compose_layout {h} (hf : layout n f) (hh : layout n h) :
    layout n (h ∘ f) := by
  unfold layout; rw [← List.map_map]; exact (hf.map h).trans hh

theorem isPath_min (h : IsPath n G) : ∃ f, layout n f ∧ cost f G = n := by
  obtain ⟨a,b,vs,es,p,r,q⟩ := h
  obtain ⟨f,eq⟩ := assign _ _ (q.nodup_iff.mpr List.nodup_range) q.length_eq
  have lay := (q.map f).symm
  rw [eq] at lay
  refine ⟨f,lay,?_⟩
  rw [cost_perm _ r,spine_travel p,eq,List.range_eq_range',travel_interval]

theorem nearMinFork (hn : 4 ≤ n) (s : simple n G) (c : connected n G)
    (minRef : cost id G = n+1) (all : ∀ g, layout n g → n+1 ≤ cost g G) :
    Nonempty (Fork n G) := by
  have np : ¬ PathShape n G := by
    rintro ⟨f,hf,q⟩
    have k := all f hf
    rw [← rename_cost (f := f) (g := f) s id (fun _ _ => rfl),cost_perm _ q,chain_min] at k
    omega
  obtain ⟨l,r,p⟩ := (c 0 (by omega) n (by omega)).inducedPath
  obtain ⟨t,perm⟩ := splitOff p.distinct (ys := G) (fun e m => (p.edges e m).1)
  have lower := p.lower
  simp [gap] at lower
  have extra := offSpine p s perm
  rw [cost_perm _ perm,cost_append] at minRef
  have st : simple n t := ⟨(List.pairwise_append.mp (perm.nodup_iff.mp s.1)).2.1,
    fun e m => ⟨(extra e m).1,(extra e m).2.1⟩⟩
  have lt := (cost_ge_length st).1
  have size : t.length = 1 := by
    by_cases nil : t = []
    · obtain ⟨g,hg,w⟩ := isPath_min (spanning c s p (by simpa [nil] using perm))
      have := all g hg; omega
    have := List.length_pos_iff.mpr nil; omega
  obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp size
  obtain ⟨lt,_,off⟩ := extra e (by simp)
  have q : G.Perm (e::r) := perm.trans (List.perm_append_comm (l₂ := [e]))
  by_cases h : e.2 ∈ l
  · have eq : edge e.2 e.1 = e := by
      simp [edge,Nat.min_eq_right (Nat.le_of_lt lt),Nat.max_eq_left (Nat.le_of_lt lt)]
    exact makeFork hn s c p (by rw [eq]; exact q : G.Perm (edge e.2 e.1::r))
      (fun k => off ⟨k,h⟩) np
  · have eq : edge e.1 e.2 = e := by
      simp [edge,Nat.min_eq_left (Nat.le_of_lt lt),Nat.max_eq_right (Nat.le_of_lt lt)]
    exact makeFork hn s c p (by rw [eq]; exact q : G.Perm (edge e.1 e.2::r)) h np

/-- Up to a permutation of vertex names, a tripod with a unit arm
    and at least one of the other two arms even. -/
def SecondShape (n : Nat) (G : Edges) :=
  ∃ f, layout n f ∧ RunnerShape n (rename f G)

theorem runner_iff {a b : Nat} (hn : 4 ≤ n) (s : simple n G) (c : connected n G)
    (np : ¬ PathShape n G) (low : MinCost n G a) (high : MaxCost n G b) :
    2*b*(n+1) = secondNumer n*a ↔ SecondShape n G := by
  obtain ⟨ub,exactBoth⟩ := runner_bound hn s c np low high
  constructor
  · intro tight
    obtain ⟨rfl,top⟩ := exactBoth tight
    obtain ⟨⟨u,hu,minu⟩,lower⟩ := low
    obtain ⟨⟨v,hv,maxv⟩,_⟩ := high
    obtain ⟨T⟩ := nearMinFork hn (rename_simple s hu) (rename_connected c hu)
      ((rename_cost (f := u) (g := u) s id (fun _ _ => rfl)).trans minu) (by
        intro g hg
        rw [rename_cost (f := u) (g := g ∘ u) s g (fun _ _ => rfl)]
        exact lower _ (compose_layout hu hg))
    obtain ⟨h,hh,key⟩ := reindex hu hv
    exact ⟨u,hu,T,(T.loss hh).2 (by rw [rename_cost s h key,maxv,top])⟩
  · rintro ⟨u,hu,T,e⟩
    obtain ⟨g,hg,gval⟩ := T.high e
    obtain ⟨h,hh,hval⟩ := T.low
    have lo := low.2 _ (compose_layout hu hh)
    have hi := high.2 _ (compose_layout hu hg)
    rw [← rename_cost (f := u) (g := h ∘ u) s h (fun _ _ => rfl),hval] at lo
    rw [← rename_cost (f := u) (g := g ∘ u) s g (fun _ _ => rfl)] at hi
    have left := Nat.mul_le_mul_left (secondNumer n) lo
    have right := Nat.mul_le_mul_right (n+1) (show secondNumer n ≤ 2*b by omega)
    omega
end PathRatio
