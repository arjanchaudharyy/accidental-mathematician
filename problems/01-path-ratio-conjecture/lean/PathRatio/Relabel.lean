import PathRatio.Sharp

namespace PathRatio
variable {n : Nat} {G H : Edges} {f g : Nat → Nat}

def rename (f : Nat → Nat) (G : Edges) := G.map (fun e => edge (f e.1) (f e.2))
def PathShape (n : Nat) (G : Edges) :=
  ∃ f, layout n f ∧ (rename f G).Perm (chain n)

theorem edge_sym (a b : Nat) : edge a b = edge b a := by
  simp [edge,Nat.min_comm,Nat.max_comm]

theorem map_edge (a b : Nat) (f : Nat → Nat) :
    edge (f (edge a b).1) (f (edge a b).2) = edge (f a) (f b) := by
  by_cases k : a ≤ b
  · rw [show edge a b = (a,b) by simp [edge,Nat.min_eq_left k,Nat.max_eq_right k]]
  · have h : b ≤ a := by omega
    rw [show edge a b = (b,a) by simp [edge,Nat.min_eq_right h,Nat.max_eq_left h]]
    exact edge_sym _ _

theorem edge_inj {a b c d : Nat} (eq : edge a b = edge c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [edge,Prod.mk.injEq] at eq
  omega

theorem rename_simple (s : simple n G) (hf : layout n f) : simple n (rename f G) := by
  induction G with
  | nil => simp [simple,rename]
  | cons a l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp s.1
    obtain ⟨ka,la⟩ := s.2 a (by simp)
    have tail := ih ⟨nd,fun e m => s.2 _ (List.mem_cons_of_mem _ m)⟩
    have a1 := layout_le hf (show a.1 ≤ n by omega)
    have a2 := layout_le hf la
    have ne : f a.1 ≠ f a.2 := fun eq => (Nat.ne_of_lt ka) (layout_inj hf (by omega) la eq)
    rw [show rename f (a::l) = edge (f a.1) (f a.2) :: rename f l by rfl]
    constructor
    · refine List.nodup_cons.mpr ⟨fun bad => ?_,tail.1⟩
      obtain ⟨b,m,eq⟩ := List.mem_map.mp bad
      obtain ⟨kb,lb⟩ := s.2 b (List.mem_cons_of_mem _ m)
      rcases edge_inj eq with ⟨h,k⟩|⟨h,k⟩
      · have eq' := Prod.ext (layout_inj hf (by omega : b.1 ≤ n) (by omega : a.1 ≤ n) h)
          (layout_inj hf lb la k)
        exact fresh (eq' ▸ m)
      · have := layout_inj hf (by omega : b.1 ≤ n) la h
        have := layout_inj hf lb (by omega : a.1 ≤ n) k
        omega
    · intro e m
      rcases List.mem_cons.mp m with rfl|m
      · simp only [edge]; omega
      · exact tail.2 e m

theorem preimage (hf : layout n f) {a} (ha : a ≤ n) :
    ∃ b, b ≤ n ∧ f b = a := by
  obtain ⟨b,m,eq⟩ := List.mem_map.mp (hf.mem_iff.mpr (List.mem_range.mpr (by omega : a < n+1)))
  exact ⟨b,Nat.le_of_lt_succ (List.mem_range.mp m),eq⟩

theorem rename_connected (c : connected n G) (hf : layout n f) : connected n (rename f G) := by
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := preimage hf ha
  obtain ⟨y,hy,rfl⟩ := preimage hf hb
  suffices ∀ u v, Walk G u v → Walk (rename f G) (f u) (f v) from this _ _ (c x hx y hy)
  intro u v w
  induction w with
  | stop => exact .stop _
  | step h _ ih => exact .step (List.mem_map.mpr ⟨_,h,map_edge _ _ _⟩) ih

theorem reindex (hf : layout n f) (hg : layout n g) :
    ∃ h, layout n h ∧ ∀ x ≤ n, h (f x) = g x := by
  classical
  let inv (y : Nat) := if k : y ≤ n then Classical.choose (preimage hf k) else 0
  let h := g ∘ inv
  have key : ∀ x ≤ n, h (f x) = g x := by
    intro x hx
    have k := layout_le hf hx
    have spec := Classical.choose_spec (preimage hf k)
    have ex := layout_inj hf spec.1 hx spec.2
    simp only [h,Function.comp_apply,inv,dif_pos k,ex]
  refine ⟨h,?_,key⟩
  have p := (hf.map h).symm
  rw [List.map_map,List.map_congr_left (f := h ∘ f) (g := g) (fun i hi => key _ (Nat.le_of_lt_succ (List.mem_range.mp hi)))] at p
  exact p.trans hg

theorem rename_cost (s : simple n G) (h : Nat → Nat)
    (eq : ∀ x ≤ n, h (f x) = g x) : cost h (rename f G) = cost g G := by
  unfold cost total rename
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e m
  obtain ⟨lt,le⟩ := s.2 e m
  simp only [Function.comp_apply,edge_cost,eq e.1 (by omega),eq e.2 le]

theorem cost_ge_length (s : simple n G) :
    G.length ≤ cost id G ∧
    (G.length = cost id G → ∀ e ∈ G, e.2 = e.1+1) := by
  induction G with
  | nil => simp
  | cons e t ih =>
    obtain ⟨lt,le⟩ := s.2 e (by simp)
    obtain ⟨lo,unit⟩ := ih ⟨(List.nodup_cons.mp s.1).2,fun _ m => s.2 _ (List.mem_cons_of_mem _ m)⟩
    simp only [cost_cons,List.length_cons,id_eq,gap]
    refine ⟨by omega,fun h a m => ?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · omega
    · exact unit (by omega) _ m

theorem Spine.len {x y vs es} (p : Spine G x y vs es) : vs.length = es.length+1 := by
  induction p <;> simp_all

theorem min_chain (s : simple n G) (p : IsPath n G) (h : cost id G = n) :
    G.Perm (chain n) := by
  obtain ⟨_,_,_,_,sp,perm,q⟩ := p
  have len := sp.len
  rw [q.length_eq,List.length_range,← perm.length_eq] at len
  have eq := (cost_ge_length s).2 (by omega)
  have sub : ∀ e ∈ G, e ∈ chain n := by
    intro e m
    have := (s.2 e m).2
    have he := eq _ m
    exact List.mem_map.mpr ⟨e.1,List.mem_range.mpr (by omega),Prod.ext rfl he.symm⟩
  obtain ⟨t,r⟩ := splitOff s.1 sub
  have k := r.length_eq
  simp only [chain,List.length_map,List.length_range,List.length_append] at k
  have : t = [] := List.length_eq_zero_iff.mp (by omega)
  simpa [this] using r.symm

theorem tight_cost (hn : 0 < n) (s : simple n G) (c : connected n G) (hf : layout n f)
    (eq : cost f G * n = peak n * cost id G) : cost id G = n := by
  obtain ⟨l,r,p⟩ := (c 0 (by omega) n (by omega)).inducedPath
  obtain ⟨u,perm⟩ := splitOff p.distinct (ys := G) (fun e m => (p.edges e m).1)
  have lo : n + cost id u ≤ cost id G := by
    rw [cost_perm id perm,cost_append]
    have h := p.lower; simp [gap] at h; omega
  have k := estimate hn s hf p perm
  have z := (ratio_arithmetic hn lo k).2 eq
  rw [z,Nat.mul_zero] at k
  have a := Nat.mul_le_mul_right n (show cost f G ≤ peak n by omega)
  have pos := peak_big n hn
  by_cases h : cost id G > n
  · have := Nat.mul_lt_mul_of_pos_left h (show 0 < peak n by omega)
    omega
  · omega

/-- Arbitrary layouts, with equality requiring the reference order itself
    to traverse the entire path in sequence. -/
theorem compare_layouts (hn : 0 < n) (s : simple n G) (c : connected n G)
    (hf : layout n f) (hg : layout n g) :
    n ≤ cost f G ∧ cost g G * n ≤ peak n * cost f G ∧
    (cost g G * n = peak n * cost f G → (rename f G).Perm (chain n)) := by
  obtain ⟨h,hh,key⟩ := reindex hf hg
  have sc := rename_simple s hf
  have cc := rename_connected c hf
  have a := path_ratio hn sc cc hh
  have b := tight_cost hn sc cc hh
  have u := rename_cost (f := f) (g := f) s id (fun _ _ => rfl)
  have v := rename_cost s h key
  rw [u,v] at a b
  exact ⟨a.1,a.2.1,fun eq => min_chain sc (a.2.2 eq) (u.trans (b eq))⟩

/-- The exact extremizers among connected simple graphs, independently
    of which numbering the input graph uses. -/
theorem equality_iff (hn : 0 < n) (s : simple n G) (c : connected n G) :
    (∃ f g, layout n f ∧ layout n g ∧ cost g G * n = peak n * cost f G) ↔
      PathShape n G := by
  constructor
  · rintro ⟨f,g,hf,hg,eq⟩
    exact ⟨f,hf,(compare_layouts hn s c hf hg).2.2 eq⟩
  · rintro ⟨f,hf,p⟩
    obtain ⟨g,hg,maxG⟩ := (path_sharp n hn).2.2.2.2
    have lay : layout n (g ∘ f) := by
      unfold layout; rw [← List.map_map]; exact (hf.map g).trans hg
    refine ⟨f,g ∘ f,hf,lay,?_⟩
    rw [← rename_cost (f := f) (g := g ∘ f) s g (fun _ _ => rfl),
        ← rename_cost (f := f) (g := f) s id (fun _ _ => rfl),
        cost_perm _ p,cost_perm _ p,maxG,chain_min]
end PathRatio
