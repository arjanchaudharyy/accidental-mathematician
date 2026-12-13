import PathRatio.Extrema

namespace PathRatio
variable {n : Nat} {G es t : Edges} {vs : List Nat} {f : Nat → Nat}

theorem three_radii (n a b c : Nat) (h : a ≠ b) (k : a ≠ c) (l : b ≠ c) :
    2*mass n + 5 ≤ (n+1)*(n+1) + rad n a + rad n b + rad n c := by
  have base : 4 ≤ rad n a + rad n b + rad n c := by
    unfold rad gap; omega
  have parity : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases parity with even|odd
  · have hsq : (n+1)*(n+1) % 2 = 1 := by rw [Nat.mul_mod,show (n+1)%2 = 1 by omega]
    unfold mass; omega
  have stronger : 5 ≤ rad n a + rad n b + rad n c := by
    have ha : rad n a % 2 = 1 := by unfold rad gap; omega
    have hb : rad n b % 2 = 1 := by unfold rad gap; omega
    have hc : rad n c % 2 = 1 := by unfold rad gap; omega
    omega
  unfold mass
  omega

theorem slot_estimate (hn : 4 ≤ n) (s : simple n G) (hf : layout n f)
    (p : Spine G 0 n vs es) (perm : G.Perm (es++t)) (slot :
      ∃ i ≤ n, i ∉ vs ∧ (i ∉ (units t).map Prod.fst ∨ i ∉ (units t).map Prod.snd)) :
    2*cost f G + 5 ≤ (n+1)*(n+1) + n*cost id t := by
  obtain ⟨i,hi,out,free⟩ := slot
  have good := offSpine p s perm
  have nd := (List.pairwise_append.mp (perm.nodup_iff.mp s.1)).2.1
  have sides (side : Edge → Nat) (which : side = Prod.fst ∨ side = Prod.snd) :
      ∀ j ∈ (units t).map side, j ≤ n := by
    intro j m
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp m
    have h := good _ (unit_mem.mp em).1
    rcases which with rfl|rfl <;> omega
  have pay := credit_bound hf vs p.vertices (onSpine p s)
  have left := pay _ (unit_distinct nd _ (.inl rfl)) (sides _ (.inl rfl))
  have right := pay _ (unit_distinct nd _ (.inr rfl)) (sides _ (.inr rfl))
  have extra := extra_bound hf vs t good
  have upper := p.upper f n
  have h0 : i ≠ 0 := fun e => out (e.symm ▸ p.first)
  have h1 : i ≠ n := fun e => out (e.symm ▸ p.last)
  have rs := three_radii n (f 0) (f n) (f i)
    (fun h => by have := layout_inj hf (Nat.zero_le _) (Nat.le_refl _) h; omega)
    (fun h => h0 (layout_inj hf hi (Nat.zero_le _) h.symm))
    (fun h => h1 (layout_inj hf hi (Nat.le_refl _) h.symm))
  have bonus (side : Edge → Nat) (which : side = Prod.fst ∨ side = Prod.snd)
      (absent : i ∉ (units t).map side) := pay (i::(units t).map side)
        (List.nodup_cons.mpr ⟨absent,unit_distinct nd _ which⟩)
        (by intro j m; rcases List.mem_cons.mp m with rfl|k
            · exact hi
            · exact sides _ which _ k)
  rw [cost_perm f perm,cost_append]
  rcases free with l|r
  · have b := bonus _ (.inl rfl) l
    rw [total_cons,show credit n f vs i = rad n (f i) by simp [credit,out]] at b
    omega
  · have b := bonus _ (.inr rfl) r
    rw [total_cons,show credit n f vs i = rad n (f i) by simp [credit,out]] at b
    omega

/-- A minimum-length walk is increasing and contains all unit edges
    whose two ends it visits. -/
theorem monotone_spine {a b} (p : Spine G a b vs es) (len : cost id es + a = b) :
    (∀ i ∈ vs, a ≤ i) ∧ (∀ i ∈ vs, i+1 ∈ vs → (i,i+1) ∈ G) := by
  induction p with
  | stop => simp
  | @step u v w l r h q fresh only ih =>
    have ll := q.lower
    rw [cost_cons,edge_cost] at len
    simp only [id_eq,gap] at len ll
    have ne : u ≠ v := fun e => fresh (e.symm ▸ q.first)
    have lt : u < v := by omega
    obtain ⟨all,step⟩ := ih (by omega)
    constructor
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|m
      · omega
      · have := all _ m; omega
    · intro i hi hj
      have j := (List.mem_cons.mp hj).resolve_left (by
        rcases List.mem_cons.mp hi with rfl|m
        · omega
        · have := all _ m; omega)
      rcases List.mem_cons.mp hi with rfl|m
      · have := all _ j
        simp only [edge,Nat.min_eq_left (Nat.le_of_lt lt),Nat.max_eq_right (Nat.le_of_lt lt)] at h
        rwa [show i+1 = v by omega]
      · exact step _ m j

theorem missing_slot (p : Spine G 0 n vs es) (perm : G.Perm (es++t))
    (len : cost id es = n) (i : Nat) (lt : i < n) (absent : (i,i+1) ∉ G) :
    ∃ j ≤ n, j ∉ vs ∧ (j ∉ (units t).map Prod.fst ∨ j ∉ (units t).map Prod.snd) := by
  have bad : ∀ e ∈ units t, e.1 = i ∨ e.2 = i+1 → False := by
    intro e m eq
    obtain ⟨em,k⟩ := unit_mem.mp m
    have h : e = (i,i+1) := Prod.ext (by simp; omega) (by simp; omega)
    exact absent (perm.mem_iff.mpr (List.mem_append.mpr (.inr (h ▸ em))))
  by_cases h : i ∈ vs
  · refine ⟨i+1,lt,fun k => absent ((monotone_spine p (by omega)).2 _ h k),.inr ?_⟩
    intro m
    obtain ⟨e,he,k⟩ := List.mem_map.mp m
    exact bad e he (.inr k)
  · refine ⟨i,by omega,h,.inl ?_⟩
    intro m
    obtain ⟨e,he,k⟩ := List.mem_map.mp m
    exact bad e he (.inl k)

/-- A length-two chord pays at least the radius of the intervening label
    when combined with the slack of its two neighboring edges. -/
theorem chord_local {a b c : Nat} (ha : a ≤ n) (hc : c ≤ n) (hb : b ≤ n) :
    2 * (gap a b + gap b c + gap a c) ≤ rad n a + rad n b + rad n c + 2*n := by
  have tr (x y : Nat) : 2*gap x y ≤ rad n x + rad n y := by unfold rad gap; omega
  have ab := tr a b
  have ac := tr a c
  have bc := tr b c
  have span : gap a b + gap b c + gap a c = 2*gap a b ∨
      gap a b + gap b c + gap a c = 2*gap b c ∨
      gap a b + gap b c + gap a c = 2*gap a c := by unfold gap; omega
  have lim : gap a b + gap b c + gap a c ≤ 2*n := by unfold gap; omega
  omega

def weight (n : Nat) (f : Nat → Nat) (e : Edge) := rad n (f e.1) + rad n (f e.2)

theorem chain_weight (n k : Nat) (f : Nat → Nat) :
    total (weight n f) (chain k) + rad n (f 0) + rad n (f k) =
      2*total (fun i => rad n (f i)) (List.range (k+1)) := by
  induction k with
  | zero => change 0 + _ + _ = 2 * (rad n (f 0) + 0); omega
  | succ k ih =>
    rw [show chain (k+1) = chain k ++ [(k,k+1)] by simp [chain,List.range_succ],
        appendSum,List.range_succ (n := k+1),appendSum]
    simp only [total_cons,total_nil,weight] at *
    omega

theorem weight_bound (n : Nat) (f : Nat → Nat) (t : Edges) :
    2*cost f t ≤ total (weight n f) t := by
  induction t with
  | nil => simp
  | cons a l ih =>
    rw [cost_cons,total_cons]
    have : 2*gap (f a.1) (f a.2) ≤ weight n f a := by unfold weight rad gap; omega
    omega

theorem chord_global (hf : layout n f) (i : Nat) (hi : i+2 ≤ n) :
    2*(cost f (chain n) + gap (f i) (f (i+2))) + 5 ≤ (n+1)*(n+1) + 2*n := by
  obtain ⟨t,q⟩ := splitOff (xs := [(i,i+1),(i+1,i+2)]) (ys := chain n) (by simp)
    (by intro e m; simp at m; rcases m with rfl|rfl <;> exact chain_mem (by omega))
  have w := chain_weight n n f
  have massEq : total (fun j => rad n (f j)) (List.range (n+1)) = mass n := by
    rw [← rad_sum n, ← permSum (rad n) hf]
    simp [total,List.map_map,Function.comp_def]
  rw [massEq, permSum _ q] at w
  rw [cost_perm f q]
  simp only [List.cons_append,List.nil_append,total_cons,weight,cost_cons] at w ⊢
  have rs := three_radii n (f 0) (f n) (f (i+1))
    (fun h => by have := layout_inj hf (Nat.zero_le _) (Nat.le_refl _) h; omega)
    (fun h => by have := layout_inj hf (Nat.zero_le _) (by omega : i+1 ≤ n) h; omega)
    (fun h => by have := layout_inj hf (Nat.le_refl _) (by omega : i+1 ≤ n) h; omega)
  have h := chord_local (layout_le hf (by omega : i ≤ n)) (layout_le hf hi)
    (layout_le hf (by omega : i+1 ≤ n))
  have u := weight_bound n f t
  omega
end PathRatio
