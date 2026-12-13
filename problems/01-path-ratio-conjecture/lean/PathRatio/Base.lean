import Std

/-! All vertices are numbered 0,...,n in the reference arrangement.
An undirected edge is stored with its lower endpoint first. -/
namespace PathRatio
abbrev Edge := Nat × Nat
abbrev Edges := List Edge

def gap (a b : Nat) := (a-b) + (b-a)
def rad (n i : Nat) := gap (2*i) n
def edge (a b : Nat) : Edge := (min a b, max a b)
def total {α : Type} (f : α → Nat) (xs : List α) := (xs.map f).sum
def cost (f : Nat → Nat) := total (fun e : Edge => gap (f e.1) (f e.2))
def simple (n : Nat) (G : Edges) := G.Nodup ∧ ∀ e ∈ G, e.1 < e.2 ∧ e.2 ≤ n
def layout (n : Nat) (f : Nat → Nat) :=
  ((List.range (n+1)).map f).Perm (List.range (n+1))

inductive Walk (G : Edges) : Nat → Nat → Prop
  | stop (x) : Walk G x x
  | step {x y z} : edge x y ∈ G → Walk G y z → Walk G x z

def connected (n : Nat) (G : Edges) := ∀ x ≤ n, ∀ y ≤ n, Walk G x y

variable {α : Type} {xs ys : List α}
@[simp] theorem total_nil (f : α → Nat) : total f [] = 0 := rfl
@[simp] theorem total_cons (f : α → Nat) (x : α) (l : List α) :
    total f (x::l) = f x + total f l := rfl

theorem permSum (f : α → Nat) (h : xs.Perm ys) : total f xs = total f ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem appendSum (f : α → Nat) (l r : List α) :
    total f (l ++ r) = total f l + total f r := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.add_assoc]

theorem extract {x : α} (h : x ∈ xs) : ∃ t, xs.Perm (x::t) := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp h
  exact ⟨_, List.perm_middle⟩

theorem splitOff (nd : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ ys) :
    ∃ t, ys.Perm (xs ++ t) := by
  induction xs generalizing ys with
  | nil => exact ⟨ys, .refl _⟩
  | cons a l ih =>
    obtain ⟨z,p⟩ := extract (sub a (by simp))
    obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
    obtain ⟨t,q⟩ := ih (ys := z) nl (by
      intro x hx
      rcases List.mem_cons.mp (p.mem_iff.mp (sub x (by simp [hx]))) with h | h
      · exact False.elim (na (h ▸ hx))
      · exact h)
    exact ⟨t,p.trans (.cons a q)⟩

theorem subSum (f : α → Nat) (nd : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ ys) :
    total f xs ≤ total f ys := by
  obtain ⟨t,p⟩ := splitOff nd sub
  rw [permSum f p, appendSum]; omega

theorem layout_le {f n} (hf : layout n f) {x} (h : x ≤ n) : f x ≤ n := by
  have := List.mem_range.mp (hf.mem_iff.mp (List.mem_map.mpr ⟨x,List.mem_range.mpr (by omega),rfl⟩))
  omega

theorem injMap {β : Type} {f : α → β} (h : (xs.map f).Nodup)
    {a b} (ha : a ∈ xs) (hb : b ∈ xs) (he : f a = f b) : a = b := by
  obtain ⟨l,p⟩ := extract ha
  have nd := List.nodup_cons.mp ((p.map f).nodup_iff.mp h)
  rcases List.mem_cons.mp (p.mem_iff.mp hb) with e|e
  · exact e.symm
  · exact False.elim (nd.1 (List.mem_map.mpr ⟨b,e,he.symm⟩))

theorem layout_inj {f n} (hf : layout n f) {x y} (hx : x ≤ n) (hy : y ≤ n)
    (he : f x = f y) : x = y :=
  injMap (hf.nodup_iff.mpr List.nodup_range) (List.mem_range.mpr (by omega))
    (List.mem_range.mpr (by omega)) he

theorem edge_cost (f : Nat → Nat) (x y : Nat) :
    gap (f (edge x y).1) (f (edge x y).2) = gap (f x) (f y) := by
  by_cases h : x ≤ y
  · simp [edge, Nat.min_eq_left h, Nat.max_eq_right h]
  · have k : y ≤ x := by omega
    simp [edge, Nat.min_eq_right k, Nat.max_eq_left k,gap,Nat.add_comm]

theorem cost_perm (f : Nat → Nat) {g h : Edges} (hp : g.Perm h) :
    cost f g = cost f h := permSum _ hp
theorem cost_append (f : Nat → Nat) (g h : Edges) :
    cost f (g++h) = cost f g + cost f h := appendSum _ _ _
@[simp] theorem cost_nil (f : Nat → Nat) : cost f [] = 0 := rfl
@[simp] theorem cost_cons (f : Nat → Nat) (e : Edge) (g : Edges) :
    cost f (e::g) = gap (f e.1) (f e.2) + cost f g := rfl
end PathRatio
