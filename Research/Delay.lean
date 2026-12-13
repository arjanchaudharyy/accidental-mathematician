import Research.Universal

namespace Universal

-- Any two reduced inverses are equal, with no primality hypothesis.
theorem unique_inverse {a x y M : Nat} (hx : a*x % M = 1) (hy : a*y % M = 1)
    (lx : x < M) (ly : y < M) : x = y := by
  calc
    x = (a*y % M * (x % M)) % M := by rw [hy, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt lx]
    _ = (a*y*x) % M := (Nat.mul_mod _ _ _).symm
    _ = (a*x*y) % M := by rw [Nat.mul_assoc, Nat.mul_comm y x, ← Nat.mul_assoc]
    _ = y := by rw [Nat.mul_mod (a*x), hx, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt ly]

theorem prefix_get {x t : Nat} (h : firstTerms x t = true) (i : Nat) (u : i < t) :
    digit x (5390*i+4604) % 5390 = 0 := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [firstTerms, Bool.and_eq_true] at h
    by_cases hi : i = t
    · subst i; exact eq_of_beq h.1
    · exact ih h.2 (by omega)

def Inverse (x : Nat) := (euler 89 * x) % modulus = 1 ∧ x < modulus

theorem witness (x : Nat) (hx : Inverse x) :
    (∀ i < 8, digit x (5390*i+4604) % 5390 = 0) ∧
      digit x 47724 % 5390 = 2695 := by
  obtain ⟨y, h⟩ := certificate
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have e := unique_inverse hx.1 h.1.1.1 hx.2 h.1.1.2
  subst x
  exact ⟨prefix_get h.1.2, h.2⟩

-- The statement is insensitive to every value past this firstTerms.
def Packed (p : Nat → Nat) := ∃ x, Inverse x ∧ ∀ i < 47725, p i = digit x i

theorem lower_bound {p : Nat → Nat} (hp : Packed p) {K : Nat} (h : Cutoff p K) :
    9 ≤ K := by
  obtain ⟨x,hx,e⟩ := hp
  obtain ⟨ok,bad⟩ := witness x hx
  by_cases b : K ≤ 8
  · have a := h 5390 4604 (by decide) (by decide) (by
      intro k hk
      rw [e _ (by omega)]
      exact ok k (by omega)) 8
    change p 47724 % 5390 = 0 at a
    rw [e 47724 (by decide),bad] at a
    contradiction
  · omega

-- Radu's theorem supplies this hypothesis for ordinary partitions.
def OddInAP (p : Nat → Nat) :=
  ∀ m r : Nat, 0 < m → r < m → ∃ k, p (m*k+r) % 2 = 1

-- A progression on which the odd part d is already known to divide every term.
def Family (p : Nat → Nat) (d r : Nat) :=
  0 < d ∧ d % 2 = 1 ∧ r < 2*d ∧ ∀ k, d ∣ p (2*d*k+r)

theorem twice {d v : Nat} (hd : d % 2 = 1) (hv : d ∣ v) :
    v % (2*d) = 0 ↔ v % 2 = 0 := by
  constructor
  · intro h
    exact Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (Nat.dvd_mul_right 2 d) (Nat.dvd_of_mod_eq_zero h))
  · intro h
    obtain ⟨z,rfl⟩ := hv
    rw [Nat.mul_mod,hd,Nat.one_mul,Nat.mod_mod] at h
    obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero h
    apply Nat.mod_eq_zero_of_dvd
    exact ⟨t, by rw [ht, ← Nat.mul_assoc, Nat.mul_comm d 2]⟩

theorem early_odd {p : Nat → Nat} (rad : OddInAP p) {K d r : Nat}
    (cut : Cutoff p K) (f : Family p d r) :
    ∃ i < K, p (2*d*i+r) % 2 = 1 := by
  obtain ⟨pos,odd,lt,div⟩ := f
  obtain ⟨j,bad⟩ := rad (2*d) r (by omega) lt
  apply Classical.byContradiction
  intro h
  have u := cut (2*d) r (by omega) lt (by
    intro k hk
    apply (twice odd (div k)).mpr
    have ne : p (2*d*k+r) % 2 ≠ 1 := fun w => h ⟨k,hk,w⟩
    omega) j
  have v := (twice odd (div j)).mp u
  omega

theorem obstruction {p : Nat → Nat} (rad : OddInAP p)
    (runs : ∀ K, ∃ d r, Family p d r ∧ ∀ k < K, p (2*d*k+r) % 2 = 0) :
    ¬ ∃ K, Cutoff p K := by
  rintro ⟨K,c⟩
  obtain ⟨d,r,f,h⟩ := runs K
  obtain ⟨i,hi,v⟩ := early_odd rad c f
  have u := h i hi
  omega

end Universal
