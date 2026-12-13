import PathRatio.Base

namespace PathRatio

/-- An induced simple path with its complete vertex list and edge list. -/
inductive Spine (G : Edges) : Nat → Nat → List Nat → Edges → Prop
 | stop (x) : Spine G x x [x] []
 | step {x y z vs es} : edge x y ∈ G → Spine G y z vs es →
    x ∉ vs → (∀ b ∈ vs, edge x b ∈ G → b = y) →
    Spine G x z (x::vs) (edge x y::es)

variable {G es : Edges} {x y z n : Nat} {vs : List Nat}
theorem Spine.first (p : Spine G y z vs es) : y ∈ vs := by cases p <;> simp
theorem Spine.last (p : Spine G y z vs es) : z ∈ vs := by
  induction p with
  | stop => simp
  | step _ _ _ _ ih => simp [ih]

theorem Spine.suffixAt (p : Spine G y z vs es) (hx : x ∈ vs) :
    ∃ l t, Spine G x z l t := by
  induction p with
  | stop => simp at hx; subst x; exact ⟨_,_,.stop _⟩
  | step a b c d ih =>
    rcases List.mem_cons.mp hx with e|e
    · subst x; exact ⟨_,_,.step a b c d⟩
    · exact ih e

/-- Attach x at the last neighbor on the old path, bypassing all chords. -/
theorem Spine.extend (p : Spine G y z vs es) (adj : edge x y ∈ G) :
    ∃ l t, Spine G x z l t := by
  suffices ∀ b ∈ vs, edge x b ∈ G → ∃ l t, Spine G x z l t from this y p.first adj
  clear adj
  induction p with
  | stop a =>
    intro b hb h
    simp at hb
    subst b
    by_cases ha : x = a
    · subst x; exact ⟨_,_,.stop _⟩
    · exact ⟨_,_,.step h (.stop _) (by simp [ha]) (by simp)⟩
  | @step a b c l t h p fresh only ih =>
    intro v hv e
    by_cases ax : x ∈ a::l
    · exact (Spine.step h p fresh only).suffixAt ax
    by_cases skip : ∃ w ∈ l, edge x w ∈ G
    · obtain ⟨w,hw,ew⟩ := skip; exact ih w hw ew
    have uniq : ∀ w ∈ a::l, edge x w ∈ G → w = a := by
      intro w hw ew
      exact (List.mem_cons.mp hw).resolve_right (fun k => skip ⟨w,k,ew⟩)
    have eq := uniq v hv e
    subst v
    exact ⟨_,_,.step e (.step h p fresh only) ax uniq⟩

theorem Walk.inducedPath (w : Walk G x z) : ∃ l t, Spine G x z l t := by
  induction w with
  | stop => exact ⟨_,_,.stop _⟩
  | step h _ ih => obtain ⟨_,_,p⟩ := ih; exact p.extend h

theorem Spine.vertices (p : Spine G x z vs es) : vs.Nodup := by
  induction p with
  | stop => simp
  | step _ _ fresh _ ih => exact List.nodup_cons.mpr ⟨fresh,ih⟩

theorem Spine.edges (p : Spine G x z vs es) :
    ∀ e ∈ es, e ∈ G ∧ e.1 ∈ vs ∧ e.2 ∈ vs := by
  induction p with
  | stop => simp
  | @step a b c l t h p _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl|m
    · have hb := p.first
      by_cases k : a ≤ b
      · simp [edge,Nat.min_eq_left k,Nat.max_eq_right k,hb] at h ⊢
        exact h
      · have k' : b ≤ a := by omega
        simp [edge,Nat.min_eq_right k',Nat.max_eq_left k',hb] at h ⊢
        exact h
    · obtain ⟨u,v,w⟩ := ih e m
      exact ⟨u,List.mem_cons_of_mem _ v,List.mem_cons_of_mem _ w⟩

theorem Spine.distinct (p : Spine G x z vs es) : es.Nodup := by
  induction p with
  | stop => simp
  | @step a b c l t h p fresh _ ih =>
    refine List.nodup_cons.mpr ⟨fun bad => ?_,ih⟩
    have m := p.edges _ bad
    by_cases k : a ≤ b
    · exact fresh (by simpa [edge,Nat.min_eq_left k] using m.2.1)
    · exact fresh (by simpa [edge,Nat.max_eq_left (show b ≤ a by omega)] using m.2.2)

theorem Spine.induced (p : Spine G x z vs es) :
    ∀ a b, a ∈ vs → b ∈ vs → a ≠ b → edge a b ∈ G → edge a b ∈ es := by
  induction p with
  | stop => simp
  | @step u v w l t h p fresh only ih =>
    intro a b ha hb ne e
    rcases List.mem_cons.mp ha with rfl|ma <;> rcases List.mem_cons.mp hb with eq|mb
    · exact False.elim (ne eq.symm)
    · rw [only b mb e]; simp
    · subst b
      rw [show edge a u = edge u a by simp [edge,Nat.min_comm,Nat.max_comm]] at e ⊢
      rw [only a ma e]; simp
    · exact List.mem_cons_of_mem _ (ih _ _ ma mb ne e)

theorem Spine.lower (p : Spine G x z vs es) : gap x z ≤ cost id es := by
  induction p with
  | stop => simp [gap]
  | step _ _ _ _ ih => rw [cost_cons,edge_cost]; simp only [id_eq]; unfold gap at *; omega

theorem Spine.upper (p : Spine G x z vs es) (f : Nat → Nat) (n : Nat) :
    2*cost f es + rad n (f x) + rad n (f z) ≤ 2*total (fun i => rad n (f i)) vs := by
  induction p with
  | stop => simp; omega
  | @step a b c l t h p fresh only ih =>
    have triangle : 2*gap (f a) (f b) ≤ rad n (f a) + rad n (f b) := by
      unfold rad gap; omega
    rw [cost_cons,edge_cost,total_cons]; omega
end PathRatio
