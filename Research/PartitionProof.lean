import Research.Partitions

namespace Partitions

theorem atZero {f : Nat → Bool} {n : Nat} (h : interval f 0 n) {i : Nat} (u : i < n) :
    f i = true := by
  have t := get (f := fun j => f (0+j)) (n := n-0) (i := i) h (by omega)
  simpa only [Nat.zero_add] using t

theorem prefix_eq {p : Nat → Nat} (h : EulerPrefix p) (n : Nat) (hn : n < 1280) :
    p n = tab n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [h n hn, show tab n = step tab n from eq_of_beq (atZero ecAll hn)]
    have e : (fun d => if 0 < d ∧ d ≤ n then p (n-d) else 0) =
             (fun d => if 0 < d ∧ d ≤ n then tab (n-d) else 0) := by
      funext d
      split
      · exact ih _ (by omega) (by omega)
      · rfl
    apply congrArg (fun back : Nat → Nat => if n == 0 then 1 else terms back 1 30 - terms back 0 30)
    exact e

def Holds (p : Nat → Nat) (m r : Nat) := ∀ k, p (m*k+r) % m = 0
def Five (p : Nat → Nat) (m r : Nat) := ∀ k < 5, p (m*k+r) % m = 0

theorem collect {f : Nat → Bool} {n : Nat} (h : ∀ i < n, f i = true) :
    every f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [every, Bool.and_eq_true]
    exact ⟨h n (by omega), ih (fun i hi => h i (by omega))⟩

theorem shortlist {p : Nat → Nat} (h : EulerPrefix p) {m r : Nat}
    (lo : 2 ≤ m) (hi : m ≤ 256) (hr : r < m) (ok : Five p m r) :
    (m,r) ∈ hits := by
  have check : test tab m r = true := by
    apply collect
    intro i u
    have b := Nat.mul_le_mul hi (show i ≤ 4 by omega)
    exact beq_iff_eq.mpr (by rw [← prefix_eq h (m*i+r) (by omega)]; exact ok i u)
  have a : row m = true := by
    have w := atZero rcAll (i := m-2) (by omega)
    simpa only [rc, Nat.sub_add_cancel lo] using w
  unfold row at a
  have v := get a hr
  simpa [check] using v

theorem four_fail {p : Nat → Nat} (h : EulerPrefix p) :
    (∀ k < 4, p (196*k+187) % 196 = 0) ∧ p 971 % 196 = 49 := by
  constructor
  · intro k hk
    rw [prefix_eq h _ (by omega)]
    have t : every (fun i => tab (196*i+187) % 196 == 0) 4 = true := by decide +kernel
    have z := get (f := fun i => tab (196*i+187) % 196 == 0) (i := k) (n := 4) t hk
    exact beq_iff_eq.mp z
  · rw [prefix_eq h _ (by decide)]
    decide +kernel

-- Coefficient support of a multiple of E(q)^3 by a series in q^d.
-- The signed coefficients of that series and Jacobi signs are absorbed in c.
def Expansion (p : Nat → Nat) (stride offset d : Nat) :=
  ∀ n, ∃ (a : Int) (xs : List (Nat × Int)),
    (∀ t ∈ xs, (t.1 * (t.1+1) / 2) % d = n % d) ∧
    (p (stride*n+offset) : Int) =
      (stride : Int) * ((d : Int)*a + (xs.map (fun t => (2*(t.1 : Int)+1)*t.2)).sum)

theorem boost {p : Nat → Nat} {s b d n : Nat} (h : Expansion p s b d)
    (key : ∀ j : Nat, j*(j+1)/2 % d = n % d → (2*j+1) % d = 0) :
    s*d ∣ p (s*n+b) := by
  obtain ⟨a,xs,support,e⟩ := h n
  have aux : ∀ ys : List (Nat × Int),
      (∀ t ∈ ys, t.1*(t.1+1)/2 % d = n % d) →
      (d : Int) ∣ (ys.map (fun t => (2*(t.1 : Int)+1)*t.2)).sum := by
    intro ys
    induction ys with
    | nil => intro _; exact Int.dvd_zero _
    | cons t ts ih =>
      intro hyp
      rw [List.map_cons, List.sum_cons]
      apply Int.dvd_add
      · have v : d ∣ 2*t.1+1 := Nat.dvd_of_mod_eq_zero (key _ (hyp t (by simp)))
        have w : (d : Int) ∣ 2*(t.1 : Int)+1 := by exact_mod_cast v
        obtain ⟨z,hz⟩ := w
        exact ⟨z*t.2, by rw [hz, Int.mul_assoc]⟩
      · exact ih (fun u hu => hyp u (by simp [hu]))
  have v : ((s : Int)*d) ∣ (p (s*n+b) : Int) := by
    rw [e]
    obtain ⟨z,hz⟩ := Int.dvd_add (Int.dvd_mul_right (d : Int) a) (aux xs support)
    exact ⟨z, by rw [hz, Int.mul_assoc]⟩
  exact_mod_cast v

theorem tri5 (j : Nat) (h : j*(j+1)/2 % 5 ≥ 2) : (2*j+1)%5 = 0 := by
  have v := Nat.mul_mod j (j+1) 10
  have a : (j%10 * ((j+1)%10))%10 = j*(j+1)%10 := v.symm
  have b : ∀ i < 10, (i*((i+1)%10))%10 ≥ 4 → (2*i+1)%5 = 0 := by
    intro i hi
    have w : every (fun k => decide ((k*((k+1)%10))%10 ≥ 4 → (2*k+1)%5 = 0)) 10 = true := by decide
    exact of_decide_eq_true (get w hi)
  have c := b (j%10) (by omega)
  rw [show (j%10+1)%10 = (j+1)%10 by omega] at c
  omega

theorem tri7 (j : Nat) (h : j*(j+1)/2 % 7 ≥ 2) (u : j*(j+1)/2 % 7 ≠ 3) :
    (2*j+1)%7 = 0 := by
  have v := Nat.mul_mod j (j+1) 14
  have w : every (fun k => decide ((k*((k+1)%14))%14 ≥ 4 →
      (k*((k+1)%14))%14 ≠ 6 → (2*k+1)%7 = 0)) 14 = true := by decide
  have c := of_decide_eq_true (get w (i := j%14) (by omega))
  rw [show (j%14+1)%14 = (j+1)%14 by omega] at c
  have even : j*(j+1)%2 = 0 := by
    rw [Nat.mul_mod]
    have e : j%2 = 0 ∨ (j+1)%2 = 0 := by omega
    rcases e with e | e <;> simp [e]
  omega

-- External analytic inputs. No declarations here postulate these results.
structure Inputs (p : Nat → Nat) : Prop where
  five : Holds p 5 4
  seven : Holds p 7 5
  eleven : Holds p 11 6
  square11 : Holds p 121 116
  lift5 : Expansion p 25 24 5
  lift7 : Expansion p 7 5 7

theorem power125 {p : Nat → Nat} (h : Expansion p 25 24 5) (i : Nat)
    (lo : 2 ≤ i) (hi : i ≤ 4) : Holds p 125 (25*i+24) := by
  intro k
  rw [show 125*k+(25*i+24) = 25*(5*k+i)+24 by omega]
  exact Nat.mod_eq_zero_of_dvd (boost (n := 5*k+i) h (fun j e => tri5 j (by omega)))

theorem power49 {p : Nat → Nat} (h : Expansion p 7 5 7) (i : Nat)
    (lo : 2 ≤ i) (hi : i ≤ 6) (ne : i ≠ 3) : Holds p 49 (7*i+5) := by
  intro k
  rw [show 49*k+(7*i+5) = 7*(7*k+i)+5 by omega]
  exact Nat.mod_eq_zero_of_dvd (boost (n := 7*k+i) h (fun j e => tri7 j (by omega) (by omega)))

theorem square5 {p : Nat → Nat} (h : Expansion p 25 24 5) : Holds p 25 24 := by
  intro k
  obtain ⟨a,xs,_,e⟩ := h k
  have w : (25 : Int) ∣ (p (25*k+24) : Int) := ⟨_,e⟩
  apply Nat.mod_eq_zero_of_dvd
  exact_mod_cast w

theorem all_twenty {p : Nat → Nat} (h : Inputs p) {m r : Nat} (u : (m,r) ∈ hits) :
    Holds p m r := by
  have h25 := square5 h.lift5
  have h19 := power49 h.lift7 2 (by decide) (by decide) (by decide)
  have h33 := power49 h.lift7 4 (by decide) (by decide) (by decide)
  have h40 := power49 h.lift7 5 (by decide) (by decide) (by decide)
  have h47 := power49 h.lift7 6 (by decide) (by decide) (by decide)
  simp only [hits, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at u
  rcases u with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h.five
  · exact h.seven
  · exact h.eleven
  · exact h25
  · intro k
    have a5 : p (35*k+19) % 5 = 0 := by
      rw [show 35*k+19 = 5*(7*k+3)+4 by omega]
      exact h.five _
    have a7 : p (35*k+19) % 7 = 0 := by
      rw [show 35*k+19 = 7*(5*k+2)+5 by omega]
      exact h.seven _
    omega
  · exact h19
  · exact h33
  · exact h40
  · exact h47
  · intro k
    have a5 : p (55*k+39) % 5 = 0 := by
      rw [show 55*k+39 = 5*(11*k+7)+4 by omega]
      exact h.five _
    have a11 : p (55*k+39) % 11 = 0 := by
      rw [show 55*k+39 = 11*(5*k+3)+6 by omega]
      exact h.eleven _
    omega
  · intro k
    have a7 : p (77*k+61) % 7 = 0 := by
      rw [show 77*k+61 = 7*(11*k+8)+5 by omega]
      exact h.seven _
    have a11 : p (77*k+61) % 11 = 0 := by
      rw [show 77*k+61 = 11*(7*k+5)+6 by omega]
      exact h.eleven _
    omega
  · exact h.square11
  · exact power125 h.lift5 2 (by decide) (by decide)
  · exact power125 h.lift5 3 (by decide) (by decide)
  · exact power125 h.lift5 4 (by decide) (by decide)
  · intro k
    have a25 : p (175*k+124) % 25 = 0 := by
      rw [show 175*k+124 = 25*(7*k+4)+24 by omega]
      exact h25 _
    have a7 : p (175*k+124) % 7 = 0 := by
      rw [show 175*k+124 = 7*(25*k+17)+5 by omega]
      exact h.seven _
    omega
  · intro k
    have a5 : p (245*k+19) % 5 = 0 := by
      rw [show 245*k+19 = 5*(49*k+3)+4 by omega]
      exact h.five _
    have a49 : p (245*k+19) % 49 = 0 := by
      rw [show 245*k+19 = 49*(5*k+0)+19 by omega]
      exact h19 _
    omega
  · intro k
    have a5 : p (245*k+89) % 5 = 0 := by
      rw [show 245*k+89 = 5*(49*k+17)+4 by omega]
      exact h.five _
    have a49 : p (245*k+89) % 49 = 0 := by
      rw [show 245*k+89 = 49*(5*k+1)+40 by omega]
      exact h40 _
    omega
  · intro k
    have a5 : p (245*k+194) % 5 = 0 := by
      rw [show 245*k+194 = 5*(49*k+38)+4 by omega]
      exact h.five _
    have a49 : p (245*k+194) % 49 = 0 := by
      rw [show 245*k+194 = 49*(5*k+3)+47 by omega]
      exact h47 _
    omega
  · intro k
    have a5 : p (245*k+229) % 5 = 0 := by
      rw [show 245*k+229 = 5*(49*k+45)+4 by omega]
      exact h.five _
    have a49 : p (245*k+229) % 49 = 0 := by
      rw [show 245*k+229 = 49*(5*k+4)+33 by omega]
      exact h33 _
    omega

theorem five_iff {p : Nat → Nat} (e : EulerPrefix p) (h : Inputs p)
    {m r : Nat} (lo : 2 ≤ m) (hi : m ≤ 256) (hr : r < m) :
    Five p m r ↔ Holds p m r :=
  ⟨fun ok => all_twenty h (shortlist e lo hi hr ok), fun ok k _ => ok k⟩
end Partitions

namespace Partitions

theorem tabulated : EulerPrefix tab := by
  intro n hn
  exact eq_of_beq (atZero ecAll hn)

theorem finite_exact {m r : Nat} (lo : 2 ≤ m) (hi : m ≤ 256) (hr : r < m) :
    Five tab m r ↔ (m,r) ∈ hits := by
  refine ⟨shortlist tabulated lo hi hr, ?_⟩
  intro u k hk
  have accept : hits.all (fun t => test tab t.1 t.2) = true := by decide +kernel
  have y : test tab m r = true := List.all_eq_true.mp accept (m,r) u
  have z := get (n := 5) (f := fun i => tab (m*i+r) % m == 0) (i := k) y hk
  exact beq_iff_eq.mp z

end Partitions

namespace Partitions
theorem extra275 {p : Nat → Nat} (h : Inputs p) : Holds p 275 149 := by
  intro k
  have a : p (275*k+149) % 25 = 0 := by
    rw [show 275*k+149 = 25*(11*k+5)+24 by omega]
    exact square5 h.lift5 _
  have b : p (275*k+149) % 11 = 0 := by
    rw [show 275*k+149 = 11*(25*k+13)+6 by omega]
    exact h.eleven _
  omega
end Partitions
