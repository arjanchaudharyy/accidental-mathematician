import PathRatio.Runner
namespace PathRatio
variable {n : Nat} {G es : Edges} {a b u v : Nat} {vs : List Nat}

theorem assign (xs ys : List Nat) (nd : xs.Nodup) (eq : xs.length = ys.length) :
    ∃ f : Nat → Nat, xs.map f = ys := by
  induction xs generalizing ys with
  | nil => simp at eq; simp [List.eq_nil_of_length_eq_zero eq.symm]
  | cons a l ih =>
    cases ys with
    | nil => simp at eq
    | cons b t =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      obtain ⟨f,rfl⟩ := ih t tail (by simpa using eq)
      let g := fun x => if x = a then b else f x
      have h : l.map g = l.map f := List.map_congr_left (by
        intro x m; simp [g,show x ≠ a from fun k => fresh (k ▸ m)])
      exact ⟨g,by rw [List.map_cons,h]; simp [g]⟩

theorem spine_travel (p : Spine G a b vs es) (f : Nat → Nat) :
    cost f es = travel (vs.map f) := by
  induction p with
  | stop => rfl
  | @step x y z l r e q _ _ ih =>
    have head : ∃ t, l = y::t := by cases q <;> exact ⟨_,rfl⟩
    obtain ⟨t,rfl⟩ := head
    rw [cost_cons,edge_cost,ih]; rfl

/-- Three arms, of lengths L.length, R.length and one. The list L
    runs toward the hub and R runs away from it. -/
structure Fork (n : Nat) (G : Edges) where
  x : Nat
  y : Nat
  hub : Nat
  leaf : Nat
  L : List Nat
  R : List Nat
  E : Edges
  path : Spine G x y (L ++ hub::R) E
  edges : G.Perm (edge hub leaf :: E)
  vertices : (leaf :: (L ++ hub::R)).Perm (List.range (n+1))
  left : 0 < L.length
  right : 0 < R.length

def Eligible (u v : Nat) := u%2 = 0 ∨ v%2 = 0
def RunnerShape (n : Nat) (G : Edges) :=
  ∃ T : Fork n G, Eligible T.L.length T.R.length

theorem Fork.size (T : Fork n G) : n = T.L.length + T.R.length + 1 := by
  have h := T.vertices.length_eq
  simp only [List.length_range,List.length_cons,List.length_append] at h; omega

theorem Fork.realize (T : Fork n G) {A B : List Nat} {i j : Nat}
    (l : A.length = T.L.length) (_r : B.length = T.R.length)
    (p : (i::(A ++ j::B)).Perm (List.range (n+1))) :
    ∃ f, layout n f ∧ cost f G = gap j i + travel (A ++ j::B) := by
  obtain ⟨f,eq⟩ := assign _ _ (T.vertices.nodup_iff.mpr List.nodup_range)
    (T.vertices.length_eq.trans p.length_eq.symm)
  have hf : layout n f := (T.vertices.map f).symm.trans (eq.symm ▸ p : _)
  simp only [List.map_cons,List.cons.injEq] at eq
  have ev := eq.2
  rw [List.map_append,List.map_cons] at ev
  have hub := (List.cons.inj (List.append_inj_right ev (by simp [l]))).1
  exact ⟨f,hf,by rw [cost_perm f T.edges,cost_cons,edge_cost,spine_travel T.path,eq.2,hub,eq.1]⟩

/-- Value patterns for the two long arms with the hub at zero. -/
def Pattern (u v : Nat) :=
  ∃ (i : Nat) (A B : List Nat), A.length = u ∧ B.length = v ∧
    (i::(A ++ 0::B)).Perm (List.range (u+v+2)) ∧
    2*(i + travel (A ++ 0::B)) = secondNumer (u+v+1)

theorem reverse_cost (l : List Nat) : travel l.reverse = travel l := by
  have snoc (a b : Nat) (l : List Nat) :
      travel ((b::l).reverse ++ [a]) = travel (b::l).reverse + gap a b := by
    suffices ∀ r : List Nat, travel ((r ++ [b]) ++ [a]) = travel (r ++ [b]) + gap a b from
      by simpa using this l.reverse
    intro r
    induction r with
    | nil => simp [travel,gap,Nat.add_comm]
    | cons x r ih =>
      cases r with
      | nil => simp [travel,gap]; omega
      | cons y r =>
        simp only [List.cons_append,travel] at ih ⊢
        omega
  match l with
  | [] => rfl
  | [_] => rfl
  | a::b::t =>
    rw [List.reverse_cons,snoc,reverse_cost (b::t),travel,Nat.add_comm]

theorem Pattern.flip (p : Pattern u v) : Pattern v u := by
  obtain ⟨i,A,B,l,r,q,h⟩ := p
  have rev : (A ++ 0::B).reverse = B.reverse ++ 0::A.reverse := by simp
  refine ⟨i,B.reverse,A.reverse,by simp [r],by simp [l],?_,?_⟩
  · rw [← rev,Nat.add_comm v u]; exact (List.Perm.cons _ (List.reverse_perm _)).trans q
  · rw [← rev,reverse_cost,Nat.add_comm v u]; exact h

theorem insertExtremes (A B : List Nat) (l : 0 < A.length) (n : Nat) :
    travel (A.map Nat.succ ++ 0::(n+2)::1::B.map Nat.succ) =
      travel (A ++ 0::B) + 2*n+4 := by
  have tail : travel (0::(n+2)::1::B.map Nat.succ) = travel (0::B) + 2*n+3 := by
    have h := travel_shift (0::B)
    rw [List.map_cons] at h
    rw [travel,travel,h]; unfold gap; omega
  induction A with
  | nil => simp at l
  | cons a A ih =>
    cases A with
    | nil =>
      simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append]
      rw [travel,tail]
      conv => rhs; rw [travel]
      unfold gap; omega
    | cons b t =>
      have k := ih (by simp)
      simp only [List.map_cons,List.cons_append] at k ⊢
      rw [travel,k]
      conv => rhs; rw [travel]
      simp only [gap]; omega

theorem Pattern.grow (p : Pattern u v) (hu : 0 < u) (hv : 0 < v) : Pattern u (v+2) := by
  obtain ⟨i,A,B,l,r,q,h⟩ := p
  let n := u+v+1
  refine ⟨i+1,A.map Nat.succ,(n+2)::1::B.map Nat.succ,by simp [l],by simp [r],?_,?_⟩
  · rw [show u+(v+2)+2 = n+2+1 by unfold n; omega,List.range_succ,List.range_succ_eq_map]
    have k := ((q.map Nat.succ).cons 0).append_right [n+2]
    simp only [List.map_cons,List.map_append,List.cons_append] at k
    let L := (i+1)::A.map Nat.succ
    let R := 1::B.map Nat.succ
    have mid : (L ++ 0::(n+2)::R).Perm ((0::(L ++ R)) ++ [n+2]) := by
      apply List.perm_middle.trans
      rw [List.cons_append (a := 0),List.append_assoc L R]
      exact .cons _ (List.Perm.append_left L (List.perm_append_comm (l₁ := [n+2])))
    exact mid.trans k
  · rw [insertExtremes A B (by omega)]
    have diff : secondNumer (u+(v+2)+1) = secondNumer (u+v+1) + 4*n+10 := by
      have k := Nat.mul_le_mul (show 3 ≤ u+v+1+1 by omega) (show 3 ≤ u+v+1+2 by omega)
      simp only [secondNumer,n,Nat.add_mul,Nat.mul_add] at k ⊢
      omega
    omega

theorem patterns (u v : Nat) (hu : 0 < u) (hv : 0 < v) (e : Eligible u v) : Pattern u v := by
  if h : 2 < v then
    have q := patterns u (v-2) hu (by omega) (by unfold Eligible at *; omega)
    simpa [Nat.sub_add_cancel (show 2 ≤ v by omega)] using q.grow hu (by omega)
  else if k : 2 < u then
    have q := patterns (u-2) v (by omega) hv (by unfold Eligible at *; omega)
    simpa [Nat.sub_add_cancel (show 2 ≤ u by omega)] using (q.flip.grow hv (by omega)).flip
  else
    have p : Pattern 1 2 := ⟨3,[2],[4,1],rfl,rfl,by decide,by decide⟩
    have q : Pattern 2 2 := ⟨3,[1,4],[5,2],rfl,rfl,by decide,by decide⟩
    unfold Eligible at e
    rcases (show u = 1 ∧ v = 2 ∨ u = 2 ∧ v = 1 ∨ u = 2 ∧ v = 2 by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact p
    · exact p.flip
    · exact q
termination_by u+v

theorem Fork.high (T : Fork n G) (e : Eligible T.L.length T.R.length) :
    ∃ f, layout n f ∧ 2*cost f G = secondNumer n := by
  obtain ⟨i,A,B,l,r,p,h⟩ := patterns _ _ T.left T.right e
  rw [show T.L.length + T.R.length + 2 = n+1 by have := T.size; omega] at p
  obtain ⟨f,hf,w⟩ := T.realize l r p
  rw [← T.size] at h
  exact ⟨f,hf,by rw [w]; simpa [gap] using h⟩
end PathRatio
