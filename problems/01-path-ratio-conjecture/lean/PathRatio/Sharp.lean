import PathRatio.Ratio
namespace PathRatio

def chain (n : Nat) : Edges := (List.range n).map (fun i => (i,i+1))

theorem chain_mem {i n} (hi : i < n) : (i,i+1) ∈ chain n :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

theorem chain_simple (n : Nat) : simple n (chain n) := by
  constructor
  · suffices ∀ l : List Nat, l.Nodup → (l.map (fun i => (i,i+1))).Nodup from
      this _ List.nodup_range
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
      simp [ha,ih hl]
  · intro e h
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp h
    exact ⟨Nat.lt_succ_self i,List.mem_range.mp m⟩

theorem chain_connected (n : Nat) : connected n (chain n) := by
  intro x hx y hy
  suffices ∀ k : Nat, ∀ a ≤ n, gap a y ≤ k → Walk (chain n) a y from this _ x hx (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro a ha e
    unfold gap at e
    rw [show a = y by omega]; exact .stop _
  | succ k ih =>
    intro a ha e
    unfold gap at e
    by_cases up : a < y
    · refine .step (y := a+1) ?_ (ih _ (by omega) (by unfold gap; omega))
      simpa [edge,Nat.min_eq_left (Nat.le_succ a),Nat.max_eq_right (Nat.le_succ a)] using
        (chain_mem (i := a) (n := n) (by omega))
    by_cases eq : a = y
    · subst a; exact .stop _
    refine .step (y := a-1) ?_ (ih _ (by omega) (by unfold gap; omega))
    have h : a-1 ≤ a := by omega
    simp only [edge,Nat.min_eq_right h,Nat.max_eq_left h]
    simpa only [show a-1+1 = a by omega] using (chain_mem (i := a-1) (n := n) (by omega))

def travel : List Nat → Nat
  | a::b::t => gap a b + travel (b::t)
  | _ => 0

theorem travel_shift (l : List Nat) : travel (l.map Nat.succ) = travel l := by
  match l with
  | [] => rfl
  | [_] => rfl
  | a::b::t =>
    rw [List.map_cons,List.map_cons,travel,travel,← List.map_cons,travel_shift (b::t)]
    simp [gap]

theorem travel_eq (n : Nat) (f : Nat → Nat) :
    travel ((List.range (n+1)).map f) = cost f (chain n) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have h : ∀ g : Nat → Nat, (List.range (n+1)).map g = g 0 :: ((List.range n).map (g ∘ Nat.succ)) := by
      intro g; rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,h,travel,← h,ih]
    unfold cost chain total
    rw [List.range_succ_eq_map,List.map_cons,List.map_cons,List.sum_cons]
    simp only [List.map_map,Function.comp_def]

theorem chain_min (n : Nat) : cost id (chain n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show chain (n+1) = chain n ++ [(n,n+1)] by simp [chain,List.range_succ]]
    rw [cost_append,ih]; simp [gap]; omega

/-- Shift the old labels by one, then insert the two new extremes
    between the first two vertices, whose labels descend. -/
theorem zigzag (n : Nat) (h : 0 < n) :
    ∃ a b t, b ≤ a ∧ (a::b::t).Perm (List.range (n+1)) ∧
      travel (a::b::t) = peak n := by
  match n with
  | 0 => omega
  | 1 => exact ⟨1,0,[], by decide, .swap 0 1 [], by decide⟩
  | 2 => exact ⟨1,0,[2], by decide, .swap 0 1 [2], by decide⟩
  | n+3 =>
    obtain ⟨a,b,t,ba,p,d⟩ := zigzag (n+1) (by omega)
    have ha := List.mem_range.mp (p.mem_iff.mp (show a ∈ a::b::t by simp))
    refine ⟨a+1,0,(n+3)::(b+1)::t.map Nat.succ, Nat.zero_le _,?_,?_⟩
    · rw [List.range_succ, List.range_succ_eq_map]
      have q := ((p.map Nat.succ).cons 0).append_right [n+3]
      simp only [List.map_cons,List.cons_append] at q
      exact (List.Perm.swap 0 (a+1) _).trans
        ((List.Perm.cons _ (.cons _ (List.perm_append_comm (l₁ := [n+3])))).trans q)
    · rw [travel] at d
      have shift := travel_shift (b::t)
      rw [List.map_cons] at shift
      rw [travel,travel,travel,shift]
      simp only [gap,peak,mass,Nat.add_mul,Nat.mul_add] at d ⊢
      have : 0 < (n+1+1)*(n+1+1) := Nat.mul_pos (by omega) (by omega)
      simp only [Nat.add_mul,Nat.mul_add] at this
      omega

theorem realize {n : Nat} {l : List Nat} (p : l.Perm (List.range (n+1))) :
    ∃ f : Nat → Nat, (List.range (n+1)).map f = l := by
  refine ⟨fun i => l[i]?.getD 0, ?_⟩
  apply List.ext_getElem
  · rw [List.length_map,p.length_eq]
  · intro i h k
    rw [List.getElem_map,List.getElem_range]
    simp [List.getElem?_eq_getElem k]

theorem path_sharp (n : Nat) (hn : 0 < n) :
    simple n (chain n) ∧ connected n (chain n) ∧ IsPath n (chain n) ∧
    cost id (chain n) = n ∧ ∃ f, layout n f ∧ cost f (chain n) = peak n := by
  obtain ⟨a,b,t,_,p,eq⟩ := zigzag n hn
  obtain ⟨f,hf⟩ := realize p
  have l : layout n f := by unfold layout; rwa [hf]
  have k : cost f (chain n) = peak n := by rw [← travel_eq,hf,eq]
  exact ⟨chain_simple n,chain_connected n,
    (path_ratio hn (chain_simple n) (chain_connected n) l).2.2 (by rw [k,chain_min]),
    chain_min n,f,l,k⟩
end PathRatio
