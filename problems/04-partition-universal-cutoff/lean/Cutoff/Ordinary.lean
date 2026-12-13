import Std

namespace Ordinary

/-- Descending positive parts, each at most the preceding part. -/
def Parts : Nat → List Nat → Prop
  | _, [] => True
  | b, a :: xs => 0 < a ∧ a ≤ b ∧ Parts a xs

/-- Choose the first part, then enumerate the remainder under that new bound. -/
def enumerate : Nat → Nat → Nat → List (List Nat)
  | 0, _, n => if n = 0 then [[]] else []
  | t+1, b, n => if n = 0 then [[]] else
      (List.range (min b n)).flatMap fun i =>
        (enumerate t (i+1) (n-(i+1))).map (List.cons (i+1))

private theorem at_zero (b : Nat) (xs : List Nat) :
    xs ∈ ([[]] : List (List Nat)) ↔ Parts b xs ∧ xs.sum = 0 := by
  cases xs with
  | nil => simp [Parts]
  | cons a xs => simp [Parts]; omega

theorem member {n t : Nat} (fuel : n ≤ t) (b : Nat) (xs : List Nat) :
    xs ∈ enumerate t b n ↔ Parts b xs ∧ xs.sum = n := by
  induction t generalizing n b xs with
  | zero =>
    have : n = 0 := by omega
    subst n; exact at_zero b xs
  | succ t ih =>
    by_cases hn : n = 0
    · subst n; exact at_zero b xs
    rw [enumerate, if_neg hn]
    constructor
    · intro hx
      obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hx
      have u := List.mem_range.mp hi
      obtain ⟨ps,sm⟩ := (ih (n := n-(i+1)) (by omega) (i+1) ys).mp hy
      rw [Parts,List.sum_cons]
      exact ⟨⟨by omega,by omega,ps⟩,by omega⟩
    · rintro ⟨ps,sm⟩
      cases xs with
      | nil => simp at sm; omega
      | cons a ys =>
        rw [Parts] at ps
        rw [List.sum_cons] at sm
        obtain ⟨ha,hb,tail⟩ := ps
        refine List.mem_flatMap.mpr ⟨a-1, List.mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_add_cancel ha]
        exact List.mem_map.mpr ⟨ys,(ih (n := n-a) (by omega) a ys).mpr ⟨tail,by omega⟩,rfl⟩

theorem unique (t b n : Nat) : (enumerate t b n).Nodup := by
  induction t generalizing b n with
  | zero => simp [enumerate]; split <;> simp
  | succ t ih =>
    rw [enumerate]
    split
    · simp
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      apply List.pairwise_map.mpr
      exact (ih (i+1) (n-(i+1))).imp (fun ne eq => ne (List.cons.inj eq).2)
    · apply List.nodup_range.imp
      intro i j ne u hu v hv eq
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
      exact ne (Nat.succ.inj (List.cons.inj eq).1)

def partitions (n : Nat) := enumerate n n n

/-- Every ordinary partition appears once. The size bound follows from the sum. -/
theorem enumeration (n : Nat) : (partitions n).Nodup ∧
    ∀ xs, xs ∈ partitions n ↔ Parts n xs ∧ xs.sum = n :=
  ⟨unique n n n,member (Nat.le_refl n) n⟩

def p (n : Nat) := (partitions n).length

-- One factor (1 - X^j) for each copy, nineteen copies at each positive j.
def productCoeff : Nat → Nat → Int
  | 0, k => if k = 0 then 1 else 0
  | t+1, k =>
    let j := t/19+1
    productCoeff t k - if j ≤ k then productCoeff t (k-j) else 0

/-- Coefficient of q^s in q^19 times the product of (1-q^(24j))^19, mod 5. -/
def A (s : Nat) : Nat :=
  if s%24 = 19 then
    let k := s/24
    (productCoeff (19*k) k % 5).toNat
  else 0

theorem leading : A 19 = 1 := by decide +kernel
theorem A_zero : A 0 = 0 := by decide +kernel
theorem bounded (s : Nat) : A s < 5 := by
  unfold A
  split
  · dsimp only; omega
  · decide

theorem examples : p 0 = 1 ∧ p 5 = 7 ∧ p 10 = 42 ∧ A 43 = 1 ∧ A 67 = 2 := by
  decide +kernel
end Ordinary
