import Std

namespace UniformReturn

def Listed (α : Type) := ∃ l : List α, ∀ x, x ∈ l

theorem fin (n : Nat) : Listed (Fin n) := by
  refine ⟨List.finRange n, fun x => List.mem_iff_getElem.mpr ⟨x.val, by simp, ?_⟩⟩
  rw [List.getElem_finRange]
  rfl

theorem prod {α β : Type} (a : Listed α) (b : Listed β) : Listed (α × β) := by
  obtain ⟨l, hl⟩ := a
  obtain ⟨r, hr⟩ := b
  refine ⟨l.flatMap (fun x => r.map (fun y => (x,y))), ?_⟩
  rintro ⟨x,y⟩
  exact List.mem_flatMap.mpr ⟨x,hl x,List.mem_map.mpr ⟨y,hr y,rfl⟩⟩

theorem maps {α β : Type} (a : Listed α) (b : Listed β) (z : β) : Listed (α → β) := by
  classical
  obtain ⟨l, hl⟩ := a
  obtain ⟨r, hr⟩ := b
  have build (s : List α) : ∃ fs : List (α → β), ∀ f : α → β,
      ∃ g ∈ fs, ∀ x ∈ s, g x = f x := by
    induction s with
    | nil => exact ⟨[fun _ => z], fun f => ⟨fun _ => z, by simp, by simp⟩⟩
    | cons i is ih =>
      obtain ⟨fs,hfs⟩ := ih
      refine ⟨fs.flatMap (fun g => r.map (fun y x => if x = i then y else g x)), ?_⟩
      intro f
      obtain ⟨g,hg,e⟩ := hfs f
      refine ⟨fun x => if x = i then f i else g x,
        List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨f i,hr _,rfl⟩⟩, ?_⟩
      intro x hx
      dsimp only
      split
      · subst x; rfl
      · rename_i ne; exact e x ((List.mem_cons.mp hx).resolve_left ne)
  obtain ⟨fs,hfs⟩ := build l
  refine ⟨fs, ?_⟩
  intro f
  obtain ⟨g,hg,e⟩ := hfs f
  rwa [show f = g from funext (fun x => (e x (hl x)).symm)]

theorem repeated {α : Type} (a : Listed α) (f : Nat → α) : ∃ i j, i < j ∧ f i = f j := by
  classical
  obtain ⟨l,h⟩ := a
  have aux (n : Nat) (s : List α) (e : s.length = n) (k : Nat)
      (u : ∀ i ≥ k, f i ∈ s) : ∃ i j, i < j ∧ f i = f j := by
    induction n generalizing s k with
    | zero =>
      have := u k (Nat.le_refl _)
      simp [List.eq_nil_of_length_eq_zero e] at this
    | succ n ih =>
      by_cases v : ∃ j > k, f k = f j
      · obtain ⟨j,hj,hv⟩ := v
        exact ⟨k,j,hj,hv⟩
      apply ih (s.erase (f k)) (by rw [List.length_erase_of_mem (u k (by omega)),e]; rfl) (k+1)
      intro i hi
      exact (List.mem_erase_of_ne (show f i ≠ f k from
        fun w => v ⟨i,hi,w.symm⟩)).mpr (u i (by omega))
  exact aux l.length l rfl 0 (fun i _ => h _)

/-- A single return time works for all trajectories even when their index set is infinite. -/
theorem simultaneous {α ι : Type} (a : Listed α) (z : α) (s : ι → Nat → α)
    (forward : ∀ x y n, s x n = s y n → s x (n+1) = s y (n+1))
    (back : ∀ x i j, s x (i+1) = s x (j+1) → s x i = s x j) :
    ∃ t, ∀ x, s x (t+1) = s x 0 := by
  classical
  have rep (n : Nat) : ∃ g : α → α, ∀ x, g (s x 0) = s x n := by
    refine ⟨fun v => if h : ∃ x, s x 0 = v then s h.choose n else z, ?_⟩
    intro x
    dsimp only
    rw [dif_pos (show ∃ y, s y 0 = s x 0 from ⟨x,rfl⟩)]
    induction n with
    | zero => exact (show ∃ y, s y 0 = s x 0 from ⟨x,rfl⟩).choose_spec
    | succ n ih => exact forward _ _ _ ih
  let g := fun n => (rep n).choose
  obtain ⟨i,j,lt,e⟩ := repeated (maps a a z) g
  refine ⟨j-i-1, fun x => ?_⟩
  have w : s x i = s x j :=
    ((rep i).choose_spec x).symm.trans ((congrFun e (s x 0)).trans ((rep j).choose_spec x))
  have aux (n m : Nat) (p : s x n = s x (n+m)) : s x 0 = s x m := by
    induction n with
    | zero => simpa using p
    | succ n ih =>
      rw [Nat.succ_add] at p
      exact ih (back x _ _ p)
  apply Eq.symm
  apply aux i
  rwa [show i+(j-i-1+1)=j by omega]
end UniformReturn
