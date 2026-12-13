import PathRatio.Tripod
namespace PathRatio
variable {n : Nat} {G es : Edges} {a b u v : Nat} {vs : List Nat}

theorem travel_interval (s k : Nat) : travel (List.range' s (k+1)) = k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [List.range'_succ,List.range'_succ,travel,← List.range'_succ,ih]
    unfold gap; omega

theorem travel_prefix (s k : Nat) (l : List Nat) :
    travel (List.range' s k ++ (s+k)::l) = k + travel ((s+k)::l) := by
  induction k generalizing s with
  | zero => simp [List.range']
  | succ k ih =>
    rw [List.range'_succ,List.cons_append,show s+(k+1) = s+1+k by omega]
    have h : ∃ t, List.range' (s+1) k ++ (s+1+k)::l = (s+1)::t := by
      cases k <;> simp [List.range']
    obtain ⟨t,ht⟩ := h
    have q := ih (s+1)
    rw [ht] at q
    rw [ht,travel,q]
    unfold gap; omega

theorem Fork.low (T : Fork n G) : ∃ f, layout n f ∧ cost f G = n+1 := by
  let u := T.L.length
  let v := T.R.length
  have nv : n = u+v+1 := T.size
  have p : ((u+1)::(List.range' 0 u ++ u::List.range' (u+2) v)).Perm (List.range (n+1)) := by
    have eq : List.range (n+1) = List.range' 0 (u+1) ++ (u+1)::List.range' (u+2) v := by
      rw [List.range_eq_range',show n+1 = (u+1)+(v+1) by omega, ← List.range'_append]
      simp [List.range'_succ]
    rw [eq]
    have h := List.perm_middle (l₁ := List.range' 0 (u+1)) (l₂ := List.range' (u+2) v) (a := u+1)
    simpa [List.range'_1_concat,List.append_assoc] using h.symm
  obtain ⟨f,hf,h⟩ := T.realize List.length_range' List.length_range' p
  have pref := travel_prefix 0 u (List.range' (u+2) v)
  rw [Nat.zero_add] at pref
  have q : travel (u :: List.range' (u+2) v) = v+1 := by
    have pos : 0 < v := T.right
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    rw [hk,List.range'_succ,travel,← List.range'_succ,travel_interval]
    unfold gap; omega
  refine ⟨f,hf,?_⟩
  rw [h,pref,q]; unfold gap; omega

theorem spine_head (p : Spine G a b vs es) : ∃ l, vs = a::l := by
  cases p <;> exact ⟨_,rfl⟩

theorem spine_last (p : Spine G a b vs es) : vs.getLast? = some b := by
  induction p with
  | stop => rfl
  | step _ _ _ _ ih => rw [List.getLast?_cons,ih]; rfl

theorem spine_full (s : simple n G) (c : connected n G)
    (p : Spine G 0 n vs es) (perm : G.Perm (edge u v :: es))
    (off : v ∉ vs) :
    u ∈ vs ∧ (v::vs).Perm (List.range (n+1)) := by
  have cover : ∀ i ≤ n, i ∈ u::v::vs := by
    intro i hi
    apply walk_closed (c 0 (Nat.zero_le _) i hi) (by simp [p.first])
    intro e he
    rcases List.mem_cons.mp (perm.mem_iff.mp he) with rfl|m
    · by_cases k : u ≤ v
      · simp [edge,Nat.min_eq_left k,Nat.max_eq_right k]
      · simp [edge,Nat.min_eq_right (show v ≤ u by omega),Nat.max_eq_left (show v ≤ u by omega)]
    · have h := p.edges _ m; simp [h.2.1,h.2.2]
  have vu := s.2 _ (perm.mem_iff.mpr (by simp : edge u v ∈ edge u v::es))
  simp only [edge] at vu
  have inside : u ∈ vs := by
    apply Classical.byContradiction
    intro out
    suffices ∀ i j, Walk G i j → j ∈ vs → i ∈ vs from
      off (this v 0 (c v (by omega) 0 (by omega)) p.first)
    intro i j w
    induction w with
    | stop => exact id
    | @step i k j adj _ ih =>
      intro m
      have km := ih m
      rcases List.mem_cons.mp (perm.mem_iff.mp adj) with eq|h
      · rcases edge_inj eq with ⟨_,rfl⟩|⟨_,rfl⟩ <;> contradiction
      · have em := p.edges _ h
        by_cases le : i ≤ k
        · simpa [edge,Nat.min_eq_left le] using em.2.1
        · simpa [edge,Nat.max_eq_left (show k ≤ i by omega)] using em.2.2
  refine ⟨inside,?_⟩
  obtain ⟨l,q⟩ := splitOff List.nodup_range (ys := v::vs) (by
    intro i hi
    rcases List.mem_cons.mp (cover i (Nat.le_of_lt_succ (List.mem_range.mp hi))) with rfl|h
    · simp [inside]
    · exact h)
  obtain ⟨t,r⟩ := splitOff (List.nodup_cons.mpr ⟨off,p.vertices⟩) (ys := List.range (n+1)) (by
    intro i m
    apply List.mem_range.mpr
    rcases List.mem_cons.mp m with rfl|k
    · omega
    · exact Nat.lt_succ_of_le (onSpine p s _ k))
  have len := q.length_eq
  have len' := r.length_eq
  simp only [List.length_append,List.length_cons,List.length_range] at len len'
  have empty : l = [] := List.eq_nil_of_length_eq_zero (by omega)
  simpa [empty] using q

theorem makeFork (hn : 4 ≤ n) (s : simple n G) (c : connected n G)
    (p : Spine G 0 n vs es) (perm : G.Perm (edge u v :: es))
    (off : v ∉ vs) (np : ¬ PathShape n G) : Nonempty (Fork n G) := by
  obtain ⟨inside,all⟩ := spine_full s c p perm off
  obtain ⟨L,R,rfl⟩ := List.mem_iff_append.mp inside
  have ends : u ≠ 0 ∧ u ≠ n := by
    have no : ¬ (∃ f, layout n f ∧ cost f G = n) := by
      rintro ⟨f,hf,k⟩
      have sc := rename_simple s hf
      have cc := rename_connected c hf
      have d := rename_cost (f := f) (g := f) s id (fun _ _ => rfl)
      by_cases r : (rename f G).Perm (chain n)
      · exact np ⟨f,hf,r⟩
      · have := (deficit (by omega) sc cc (show layout n id by simp [layout]) r).1
        omega
    have k := all.length_eq
    simp only [List.length_cons,List.length_range] at k
    have label (i : Nat) (l : List Nat) (q : (i::l).Perm (List.range (n+1))) :
        ∃ f, layout n f ∧ f v = i ∧ (L ++ u::R).map f = l := by
      obtain ⟨f,hf⟩ := assign _ _ (all.nodup_iff.mpr List.nodup_range) (all.length_eq.trans q.length_eq.symm)
      exact ⟨f,(all.map f).symm.trans (by rwa [hf]),List.cons.inj hf⟩
    constructor
    · intro h
      obtain ⟨f,hf,hv,eq⟩ := label 0 (List.range' 1 n) (by
        rw [List.range_eq_range',List.range'_succ])
      obtain ⟨w,hw⟩ := spine_head p
      have hfu : f u = 1 := by
        obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [hw,List.map_cons,hj,List.range'_succ] at eq
        rw [h]; exact (List.cons.inj eq).1
      apply no
      refine ⟨f,hf,?_⟩
      rw [cost_perm _ perm,cost_cons,edge_cost,hfu,hv,spine_travel p,eq]
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [travel_interval]; unfold gap; omega
    · intro h
      obtain ⟨f,hf,hv,eq⟩ := label n (List.range n) (by
        rw [List.range_succ]; exact List.perm_append_comm (l₁ := [n]))
      obtain ⟨w,hw⟩ := List.getLast?_eq_some_iff.mp (spine_last p)
      apply no
      refine ⟨f,hf,?_⟩
      rw [cost_perm _ perm,cost_cons,edge_cost,hv,spine_travel p,eq,List.range_eq_range']
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hfu : f u = j := by
        rw [hw,List.map_append,List.range_succ] at eq
        have e := congrArg List.getLast? eq
        simpa [h] using e
      rw [hfu,travel_interval]; unfold gap; omega
  have l : 0 < L.length := by
    cases L with
    | nil =>
      obtain ⟨t,h⟩ := spine_head p
      simp at h
      exact False.elim (ends.1 h.1)
    | cons => simp
  have r : 0 < R.length := by
    cases R with
    | nil => have h := spine_last p; simp at h; exact False.elim (ends.2 h)
    | cons => simp
  exact ⟨⟨0,n,u,v,L,R,es,p,perm,all,l,r⟩⟩
end PathRatio
