import PathRatio.Spine

namespace PathRatio

def mass (n : Nat) := (n+1)*(n+1)/2
def peak (n : Nat) := mass n - 1

theorem rad_sum (n : Nat) : total (rad n) (List.range (n+1)) = mass n := by
  match n with
  | 0 => decide
  | 1 => decide
  | n+2 =>
    have shift : total (rad (n+2)) ((List.range (n+1)).map Nat.succ) =
        total (rad n) (List.range (n+1)) := by
      unfold total
      rw [List.map_map]
      have eq : rad (n+2) ∘ Nat.succ = rad n := by
        funext x; simp only [Function.comp_apply,rad,gap]; omega
      rw [eq]
    rw [List.range_succ,appendSum,List.range_succ_eq_map,total_cons,shift,rad_sum n]
    simp only [total_cons,total_nil,rad,gap,mass,Nat.add_mul,Nat.mul_add]
    omega

theorem peak_big (n : Nat) (hn : 0 < n) : n*n < 2*peak n := by
  by_cases h : n = 1
  · subst n; decide
  simp only [peak,mass,Nat.add_mul,Nat.mul_add]
  have : 0 < n*n := Nat.mul_pos hn hn
  omega

def units (es : Edges) := es.filter (fun e => e.2 == e.1 + 1)

theorem unit_mem {es : Edges} {e : Edge} :
    e ∈ units es ↔ e ∈ es ∧ e.2 = e.1+1 := by simp [units]

theorem unit_distinct {es : Edges} (nd : es.Nodup) (side : Edge → Nat)
    (which : side = Prod.fst ∨ side = Prod.snd) : ((units es).map side).Nodup := by
  induction es with
  | nil => simp [units]
  | cons a t ih =>
    obtain ⟨fresh,nt⟩ := List.nodup_cons.mp nd
    by_cases h : a.2 = a.1+1
    · have eq : units (a::t) = a :: units t := by simp [units,h]
      rw [eq,List.map_cons,List.nodup_cons]
      refine ⟨?_,ih nt⟩
      intro bad
      obtain ⟨b,m,e⟩ := List.mem_map.mp bad
      obtain ⟨bt,bh⟩ := unit_mem.mp m
      have ba : b = a := by
        rcases which with rfl|rfl <;> apply Prod.ext <;> omega
      exact fresh (ba ▸ bt)
    · have eq : units (a::t) = units t := by simp [units,h]
      rw [eq]; exact ih nt

def credit (n : Nat) (f : Nat → Nat) (vs : List Nat) (v : Nat) :=
  if v ∈ vs then 0 else rad n (f v)

/-- An extra edge of length ≥ 2 pays for itself. A unit edge must
    touch a vertex outside the spine, which contributes its radius. -/
theorem extra_bound {n : Nat} {f : Nat → Nat} (hf : layout n f)
    (vs : List Nat) (t : Edges)
    (good : ∀ e ∈ t, e.1 < e.2 ∧ e.2 ≤ n ∧ ¬ (e.1 ∈ vs ∧ e.2 ∈ vs)) :
    2*cost f t ≤ n*cost id t +
      total (credit n f vs) ((units t).map Prod.fst) +
      total (credit n f vs) ((units t).map Prod.snd) := by
  induction t with
  | nil => simp [units]
  | cons a l ih =>
    have rec := ih (fun e he => good e (List.mem_cons_of_mem _ he))
    obtain ⟨lt,le,out⟩ := good a (by simp)
    have ha := layout_le hf (show a.1 ≤ n by omega)
    have hb := layout_le hf le
    rw [cost_cons,cost_cons,Nat.mul_add n]
    simp only [id_eq]
    by_cases h : a.2 = a.1+1
    · have eq : units (a::l) = a :: units l := by simp [units,h]
      have e1 : gap a.1 a.2 = 1 := by unfold gap; omega
      have pay : 2*gap (f a.1) (f a.2) ≤ n + credit n f vs a.1 + credit n f vs a.2 := by
        unfold credit rad gap
        split <;> split <;> first | omega | exact False.elim (out ⟨by assumption,by assumption⟩)
      rw [eq,e1,Nat.mul_one]; simp only [List.map_cons,total_cons]; omega
    · have eq : units (a::l) = units l := by simp [units,h]
      have pay := Nat.mul_le_mul_left n (show 2 ≤ gap a.1 a.2 by unfold gap; omega)
      have : gap (f a.1) (f a.2) ≤ n := by unfold gap; omega
      rw [eq]; omega

theorem credit_bound {n : Nat} {f : Nat → Nat} (hf : layout n f)
    (vs : List Nat) (nd : vs.Nodup) (small : ∀ i ∈ vs, i ≤ n)
    (u : List Nat) (nu : u.Nodup) (su : ∀ i ∈ u, i ≤ n) :
    total (fun i => rad n (f i)) vs + total (credit n f vs) u ≤ mass n := by
  obtain ⟨t,p⟩ := splitOff nd (ys := List.range (n+1))
    (fun i hi => List.mem_range.mpr (Nat.lt_succ_of_le (small i hi)))
  have cover := subSum (credit n f vs) nu (ys := List.range (n+1))
    (fun i hi => List.mem_range.mpr (Nat.lt_succ_of_le (su i hi)))
  have zero : total (credit n f vs) vs = 0 := by
    suffices ∀ l : List Nat, (∀ i ∈ l, i ∈ vs) → total (credit n f vs) l = 0 from
      this vs (fun _ h => h)
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      rw [total_cons,ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]
      simp [credit,h a (by simp)]
  have dom : total (credit n f vs) t ≤ total (fun i => rad n (f i)) t := by
    clear p
    induction t with
    | nil => simp
    | cons a l ih =>
      rw [total_cons,total_cons]
      exact Nat.add_le_add (by unfold credit; split <;> simp) ih
  have massEq : total (fun i => rad n (f i)) (List.range (n+1)) = mass n := by
    rw [← rad_sum n, ← permSum (rad n) hf]
    simp [total,List.map_map,Function.comp_def]
  rw [permSum _ p,appendSum,zero] at cover
  rw [permSum _ p,appendSum] at massEq
  omega
end PathRatio
