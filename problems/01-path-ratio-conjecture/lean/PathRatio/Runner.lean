import PathRatio.Second
namespace PathRatio
variable {n : Nat} {G t : Edges} {f : Nat → Nat}

theorem chords (s : simple n G) (q : G.Perm (chain n ++ t)) :
    ∀ e ∈ t, e.1+2 ≤ e.2 ∧ e.2 ≤ n := by
  intro e m
  obtain ⟨lt,le⟩ := s.2 e (q.mem_iff.mpr (List.mem_append.mpr (.inr m)))
  have ne : e.2 ≠ e.1+1 := by
    intro eq
    have he : e ∈ chain n := List.mem_map.mpr ⟨e.1,List.mem_range.mpr (by omega),Prod.ext rfl eq.symm⟩
    exact (List.pairwise_append.mp (q.nodup_iff.mp s.1)).2.2 _ he _ m rfl
  exact ⟨by omega,le⟩

theorem chords_bound (hf : layout n f) (h : ∀ e ∈ t, e.1+2 ≤ e.2 ∧ e.2 ≤ n) :
    2*cost f t ≤ n*cost id t := by
  induction t with
  | nil => simp
  | cons e l ih =>
    have tail := ih (fun i m => h _ (List.mem_cons_of_mem _ m))
    obtain ⟨d,le⟩ := h e (by simp)
    have a := layout_le hf (show e.1 ≤ n by omega)
    have b := layout_le hf le
    have pay := Nat.mul_le_mul_left n (show 2 ≤ gap e.1 e.2 by unfold gap; omega)
    have : gap (f e.1) (f e.2) ≤ n := by unfold gap; omega
    rw [cost_cons,cost_cons,Nat.mul_add n]; simp only [id_eq]; omega

theorem plain_upper (hf : layout n f) : 2*cost f (chain n) ≤ (n+1)*(n+1) := by
  have w := chain_weight n n f
  have he : total (fun j => rad n (f j)) (List.range (n+1)) = mass n := by
    rw [← rad_sum n, ← permSum (rad n) hf]; simp [total,List.map_map,Function.comp_def]
  have := weight_bound n f (chain n)
  rw [he] at w
  unfold mass at w
  omega

theorem with_chords (hn : 4 ≤ n) (s : simple n G) (hf : layout n f)
    (q : G.Perm (chain n ++ t)) (nonempty : t ≠ []) :
    n+2 ≤ cost id G ∧ 2*cost f G + 5 ≤ (n+1)*(n+1) + n*(cost id G-n) := by
  cases t with
  | nil => contradiction
  | cons e l =>
    have h := chords s q
    have tail := chords_bound hf (t := l) (fun _ m => h _ (List.mem_cons_of_mem _ m))
    obtain ⟨d,le⟩ := h e (by simp)
    rw [cost_perm id q,cost_perm f q,cost_append,cost_append,chain_min,cost_cons,cost_cons]
    simp only [id_eq,Nat.add_sub_cancel_left,Nat.mul_add n (gap e.1 e.2)]
    have ge : 2 ≤ gap e.1 e.2 := by unfold gap; omega
    refine ⟨by omega,?_⟩
    by_cases eq : e.2 = e.1+2
    · have a := chord_global hf e.1 (by omega)
      rw [← eq] at a
      have pay := Nat.mul_le_mul_left n ge
      omega
    · have a := layout_le hf (show e.1 ≤ n by omega)
      have b := layout_le hf le
      have edgeBound : gap (f e.1) (f e.2) ≤ n := by unfold gap; omega
      have pay := Nat.mul_le_mul_left n (show 3 ≤ gap e.1 e.2 by unfold gap; omega)
      have k := (path_ratio (by omega) (chain_simple n) (chain_connected n) hf).2.1
      rw [chain_min] at k
      have ub := Nat.le_of_mul_le_mul_right k (show 0 < n by omega)
      have pos := peak_big n (by omega)
      unfold peak mass at ub pos
      omega

theorem deficit (hn : 4 ≤ n) (s : simple n G) (c : connected n G) (hf : layout n f)
    (notChain : ¬ G.Perm (chain n)) :
    n+1 ≤ cost id G ∧ 2*cost f G + 5 ≤ (n+1)*(n+1) + n*(cost id G-n) := by
  by_cases missing : ∃ i, i < n ∧ (i,i+1) ∉ G
  · obtain ⟨i,lt,absent⟩ := missing
    obtain ⟨l,r,p⟩ := (c 0 (by omega) n (by omega)).inducedPath
    obtain ⟨u,perm⟩ := splitOff p.distinct (ys := G) (fun e m => (p.edges e m).1)
    have low := p.lower
    simp [gap] at low
    have sum : cost id G = cost id r + cost id u := by rw [cost_perm id perm,cost_append]
    by_cases exactLen : cost id r = n
    · have slot := missing_slot p perm exactLen i lt absent
      have up := slot_estimate hn s hf p perm slot
      have hu : 0 < cost id u := by
        by_cases empty : u = []
        · have all := spanning c s p (by simpa [empty] using perm)
          rw [empty,cost_nil] at sum
          exact False.elim (notChain (min_chain s all (by omega)))
        · cases u with
          | nil => contradiction
          | cons e t =>
            have h := (offSpine p s perm e (by simp)).1
            simp [gap]; omega
      rw [show cost id G - n = cost id u by omega]; omega
    · have up := estimate (by omega) s hf p perm
      have mul := Nat.mul_le_mul_left n (show cost id u + 1 ≤ cost id G - n by omega)
      rw [Nat.mul_succ] at mul
      have pos := peak_big n (by omega)
      unfold peak mass at up pos; omega
  · obtain ⟨t,p⟩ := splitOff (chain_simple n).1 (ys := G) (by
      intro e m
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
      exact Classical.byContradiction (fun h => missing ⟨_,List.mem_range.mp hi,h⟩))
    have nonempty : t ≠ [] := fun k => notChain (by simpa [k] using p)
    have h := with_chords hn s hf p nonempty
    exact ⟨by omega,h.2⟩

def secondNumer (n : Nat) := (n+1)*(n+2)-6

theorem second_arithmetic {a b : Nat} (hn : 4 ≤ n)
    (low : n+1 ≤ a) (bound : 2*b + 5 ≤ (n+1)*(n+1) + n*(a-n)) :
    2*b*(n+1) ≤ secondNumer n*a ∧
    (2*b*(n+1) = secondNumer n*a → a = n+1 ∧ 2*b = secondNumer n) := by
  let k := a-(n+1)
  have ak : a = n+1+k := by unfold k; omega
  have step : secondNumer n = n*(n+1) + (2*n-4) := by
    simp only [secondNumer,Nat.add_mul,Nat.mul_add]; omega
  have ub : 2*b ≤ secondNumer n + n*k := by
    rw [show a-n = k+1 by omega,Nat.mul_succ] at bound
    rw [step]
    simp only [Nat.add_mul,Nat.mul_add] at bound ⊢; omega
  have hi := Nat.mul_le_mul_right (n+1) ub
  rw [Nat.add_mul,Nat.mul_right_comm n k] at hi
  rw [ak,Nat.mul_add (secondNumer n) (n+1)]
  by_cases h : k = 0
  · rw [h,Nat.mul_zero,Nat.add_zero]
    refine ⟨by simpa [h] using hi,fun eq => ⟨rfl,?_⟩⟩
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n+1) eq
  · have := Nat.mul_lt_mul_of_pos_right (show n*(n+1) < secondNumer n by omega)
      (show 0 < k by omega)
    omega

/-- Sharp numerical upper bound for every nonpath, including cyclic graphs. -/
theorem runner_bound {a b : Nat} (hn : 4 ≤ n) (s : simple n G) (c : connected n G)
    (np : ¬ PathShape n G) (low : MinCost n G a) (high : MaxCost n G b) :
    2*b*(n+1) ≤ secondNumer n*a ∧
    (2*b*(n+1) = secondNumer n*a → a = n+1 ∧ 2*b = secondNumer n) := by
  obtain ⟨⟨u,hu,rfl⟩,_⟩ := low
  obtain ⟨⟨v,hv,rfl⟩,_⟩ := high
  obtain ⟨h,hh,key⟩ := reindex hu hv
  have z := deficit hn (rename_simple s hu) (rename_connected c hu) hh
    (fun p => np ⟨u,hu,p⟩)
  rw [rename_cost (f := u) (g := u) s id (fun _ _ => rfl),rename_cost s h key] at z
  exact second_arithmetic hn z.1 z.2
end PathRatio
