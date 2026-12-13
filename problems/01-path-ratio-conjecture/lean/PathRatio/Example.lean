import PathRatio.Classification
namespace PathRatio

/-- Attach vertex n to vertex 2 of the path on 0,...,n-1. -/
def exampleGraph (n : Nat) : Edges := (2,n)::chain (n-1)
variable {n : Nat}
theorem example_simple (hn : 4 ≤ n) : simple n (exampleGraph n) := by
  have s := chain_simple (n-1)
  constructor
  · refine List.nodup_cons.mpr ⟨fun h => ?_,s.1⟩
    have k := (s.2 _ h).2
    simp at k; omega
  · intro e he
    rcases List.mem_cons.mp he with rfl|m
    · simp; omega
    · obtain ⟨a,b⟩ := s.2 _ m
      exact ⟨a,by omega⟩

theorem example_connected (hn : 4 ≤ n) : connected n (exampleGraph n) := by
  have core (x y : Nat) (a : x < n) (b : y < n) : Walk (exampleGraph n) x y := by
    suffices ∀ i j, Walk (chain (n-1)) i j → Walk (exampleGraph n) i j from
      this _ _ (chain_connected _ _ (by omega) _ (by omega))
    intro i j h
    induction h with
    | stop => exact .stop _
    | step e _ ih => exact .step (List.mem_cons_of_mem _ e) ih
  have h : edge 2 n ∈ exampleGraph n := by
    have k : 2 ≤ n := by omega
    simp [edge,Nat.min_eq_left k,Nat.max_eq_right k,exampleGraph]
  have toN (x : Nat) (a : x < n) : Walk (exampleGraph n) x n := by
    suffices ∀ i j, Walk (exampleGraph n) i j → Walk (exampleGraph n) j n →
        Walk (exampleGraph n) i n from this x 2 (core x 2 a (by omega)) (.step h (.stop _))
    intro i j w
    induction w with
    | stop => exact id
    | step e _ ih => exact fun w => .step e (ih w)
  intro x hx y hy
  by_cases k : x < n
  · by_cases l : y < n
    · exact core _ _ k l
    · rw [show y = n by omega]; exact toN _ k
  rw [show x = n by omega]
  by_cases l : y < n
  · exact .step (by rwa [edge_sym] : edge n 2 ∈ exampleGraph n) (core _ _ (by omega) l)
  · rw [show y = n by omega]; exact .stop _

theorem example_spine (k m : Nat) (len : k+m+1 = n) :
    Spine (exampleGraph n) k (n-1) (List.range' k (m+1))
      ((List.range' k m).map (fun i => (i,i+1))) := by
  induction m generalizing k with
  | zero =>
    rw [show n-1 = k by omega]; exact .stop _
  | succ m ih =>
    rw [List.range'_succ,List.range'_succ (s := k) (n := m),List.map_cons]
    have eq : edge k (k+1) = (k,k+1) := by
      simp [edge,Nat.min_eq_left (Nat.le_succ _),Nat.max_eq_right (Nat.le_succ _)]
    rw [← eq]
    refine Spine.step ?_ (ih (k+1) (by omega)) ?_ ?_
    · rw [eq]; exact List.mem_cons_of_mem _ (chain_mem (by omega))
    · simp only [List.mem_range'_1]; omega
    · intro b m' h
      have := List.mem_range'_1.mp m'
      rw [show edge k b = (k,b) by simp [edge,Nat.min_eq_left (by omega : k ≤ b),
        Nat.max_eq_right (by omega : k ≤ b)]] at h
      rcases List.mem_cons.mp h with e|e
      · simp at e; omega
      · obtain ⟨a,_,eq'⟩ := List.mem_map.mp e
        simp at eq'; omega

theorem example_fork (hn : 4 ≤ n) : RunnerShape n (exampleGraph n) := by
  have l : [0,1] ++ 2 :: List.range' 3 (n-3) = List.range n := by
    conv => rhs; rw [List.range_eq_range',show n = n-3+1+1+1 by omega]
    rw [List.range'_succ,List.range'_succ,List.range'_succ]
    rfl
  have p := example_spine (n := n) 0 (n-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n),← List.range_eq_range',← List.range_eq_range',← l] at p
  have es : (exampleGraph n).Perm (edge 2 n :: chain (n-1)) := by
    simp [exampleGraph,edge,Nat.min_eq_left (by omega : 2 ≤ n),Nat.max_eq_right (by omega : 2 ≤ n)]
  have all : (n :: ([0,1] ++ 2 :: List.range' 3 (n-3))).Perm (List.range (n+1)) := by
    rw [l,List.range_succ]; exact List.perm_append_comm (l₁ := [n])
  exact ⟨⟨0,n-1,2,n,[0,1],List.range' 3 (n-3),chain (n-1),p,es,all,
    by decide,by rw [List.length_range']; omega⟩,.inl (by change 2 % 2 = 0; decide)⟩

theorem rename_id {G} (s : simple n G) : rename id G = G := by
  unfold rename
  have eq : G.map (fun e => edge (id e.1) (id e.2)) = G.map id := by
    apply List.map_congr_left
    intro e m
    have h := Nat.le_of_lt (s.2 e m).1
    simp [edge,Nat.min_eq_left h,Nat.max_eq_right h]
  rw [eq,List.map_id]

theorem runner_attained (hn : 4 ≤ n) :
    ∃ G a b, simple n G ∧ connected n G ∧ ¬ PathShape n G ∧
      MinCost n G a ∧ MaxCost n G b ∧ 2*b*(n+1) = secondNumer n*a := by
  have s := example_simple hn
  have c := example_connected hn
  obtain ⟨a,b,lo,hi⟩ := extrema_exist s
  have np : ¬ PathShape n (exampleGraph n) := by
    rintro ⟨f,hf,p⟩
    have unit (i j : Nat) (m : (i,j) ∈ exampleGraph n) : gap (f i) (f j) = 1 := by
      have he := p.mem_iff.mp (List.mem_map.mpr ⟨(i,j),m,rfl⟩ : edge (f i) (f j) ∈ rename f (exampleGraph n))
      obtain ⟨k,_,eq⟩ := List.mem_map.mp he
      simp only [edge,Prod.mk.injEq] at eq
      unfold gap; omega
    have a1 := unit 1 2 (List.mem_cons_of_mem _ (chain_mem (by omega)))
    have a2 := unit 2 3 (List.mem_cons_of_mem _ (chain_mem (by omega)))
    have a3 := unit 2 n (by simp [exampleGraph])
    have ne (i j : Nat) (li : i ≤ n) (lj : j ≤ n) (k : i ≠ j) : f i ≠ f j :=
      fun eq => k (layout_inj hf li lj eq)
    have n1 := ne 1 3 (by omega) (by omega) (by decide)
    have n2 := ne 1 n (by omega) (by omega) (by omega)
    have n3 := ne 3 n (by omega) (by omega) (by omega)
    unfold gap at a1 a2 a3
    omega
  refine ⟨_,a,b,s,c,np,lo,hi,(runner_iff hn s c np lo hi).mpr ?_⟩
  exact ⟨id,by simp [layout],by rw [rename_id s]; exact example_fork hn⟩
end PathRatio
