import Std
/- Lean 4.19.0. Conditional theorem for ordinary partitions.
   The three unproved hypotheses are printed at the end of the file. -/

-- Cutoff/Universal.lean

namespace Universal
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def Cutoff (p : Nat → Nat) (K : Nat) : Prop :=
  ∀ m r : Nat, 2 ≤ m → r < m →
    (∀ k < K, p (m*k+r) % m = 0) → ∀ k, p (m*k+r) % m = 0

end Universal

-- Cutoff/Index.lean

namespace DelayProof

private theorem odd_power_mod {x n : Nat} (hx : x^2 % 24 = 1) (hn : n % 2 = 1) :
    x^n % 24 = x % 24 := by
  have h : ∀ t : Nat, x^(2*t) % 24 = 1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, hx]
  rw [show n = 2*(n/2)+1 by omega, Nat.pow_add, Nat.pow_one, Nat.mul_mod,
    h, Nat.one_mul, Nat.mod_mod]

theorem index_mod {Q a b : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hq : Q^2 % 24 = 1) : (5^a*Q^b*(19*Q)+1)%24=0 := by
  have h5 := odd_power_mod (x := 5) (by decide) ha
  have hQQ : Q^b * Q % 24 = 1 := by
    rw [Nat.mul_mod, odd_power_mod hq hb, ← Nat.mul_mod, ← Nat.pow_two, hq]
  rw [Nat.mul_assoc (5^a), Nat.mul_left_comm (Q^b) 19 Q, Nat.add_mod,
      Nat.mul_mod (5^a), h5, Nat.mul_mod 19, hQQ]

/-- Reduce the chosen target 19Q modulo 120. Every earlier tested multiplier
is positive and below Q, but the target itself is a multiple of Q. -/
theorem choose_index {N Q K : Nat} (hQ : 120*(K+1) < Q) (hN : 1 < N)
    (hm : (N*(19*Q)+1)%24=0) (h5 : Q%5≠0) :
    ∃ c r j : Nat, c < 120 ∧ r < 5*N ∧ (∀ k, 24*(5*N*k+r) = N*(120*k+c)+1) ∧
      (∀ k, (120*k+c)%5 ≠ 0) ∧ (∀ k<K, (120*k+c)%Q ≠ 0) ∧ 120*j+c=19*Q := by
  let c := (19*Q)%120
  let j := (19*Q)/120
  have target : 120*j+c=19*Q := Nat.div_add_mod _ _
  have hc : c < 120 := Nat.mod_lt _ (by decide)
  have nz : c%5 ≠ 0 := by omega
  have expansion : N*(19*Q) = 120*(N*j) + N*c := by
    rw [← target, Nat.mul_add, Nat.mul_left_comm N 120]
  rw [expansion] at hm
  let r := (N*c+1)/24
  have hr : 24*r=N*c+1 := by omega
  refine ⟨c, r, j, hc, ?_, ?_, ?_, ?_, target⟩
  · have h := Nat.mul_le_mul_left N (show c ≤ 119 by omega)
    rw [Nat.mul_comm N 119] at h
    omega
  · intro k
    rw [Nat.mul_add, hr, Nat.mul_add N, Nat.mul_assoc 5, ← Nat.mul_assoc 24,
      Nat.mul_left_comm N 120]
    omega
  · intro k
    omega
  · intro k hk
    rw [Nat.mod_eq_of_lt (show 120*k+c<Q by omega)]
    omega

/-- Before the chosen target, every earlier multiple of Q would have the same
quotient modulo 24, which is impossible for quotients below 19. -/
theorem before {Q j c : Nat} (_h5 : Q%5≠0) (h24 : Q^2%24=1)
    (hj : 120*j+c=19*Q) : ∀ k<j, (120*k+c)%Q≠0 := by
  intro k hk he
  obtain ⟨y, hy⟩ := Nat.dvd_of_mod_eq_zero he
  have hlt : y < 19 := by
    apply Classical.byContradiction; intro hn
    have h := Nat.mul_le_mul_left Q (show 19 ≤ y by omega)
    rw [Nat.mul_comm Q 19] at h
    omega
  have inv : ∀ t : Nat, Q*(Q*t)%24=t%24 := by
    intro t
    rw [← Nat.mul_assoc, ← Nat.pow_two, Nat.mul_mod, h24, Nat.one_mul, Nat.mod_mod]
  have z : Q*y%24=Q*19%24 := by rw [Nat.mul_comm Q 19]; omega
  have w : Q*(Q*y)%24=Q*(Q*19)%24 := by
    rw [Nat.mul_mod Q (Q*y), Nat.mul_mod Q (Q*19), z]
  rw [inv, inv] at w
  omega

theorem notfive {Q b : Nat} (h5 : Q%5≠0) : Q^b%5≠0 := by
  induction b with
  | zero => rw [Nat.pow_zero]; decide
  | succ b ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    have h : Q%5=1 ∨ Q%5=2 ∨ Q%5=3 ∨ Q%5=4 := by omega
    rcases h with h | h | h | h <;> rw [h] <;> omega

end DelayProof

-- Cutoff/Prime.lean

namespace DelayProof

def Prime (Q : Nat) : Prop := 2 ≤ Q ∧ ∀ d, d ∣ Q → d = 1 ∨ d = Q

private theorem has_prime {n : Nat} (hn : 2 ≤ n) : ∃ q, Prime q ∧ q ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases p : Prime n
    · exact ⟨n,p,Nat.dvd_refl n⟩
    · apply Classical.byContradiction
      intro h
      apply p
      refine ⟨hn, ?_⟩
      intro d hd
      have le := Nat.le_of_dvd (by omega : 0 < n) hd
      by_cases h1 : d = 1
      · exact Or.inl h1
      by_cases h2 : d = n
      · exact Or.inr h2
      have h0 : d ≠ 0 := by
        intro e
        subst d
        simp at hd
        omega
      obtain ⟨q,pq,hq⟩ := ih d (by omega) (by omega)
      exact False.elim (h ⟨q,pq,Nat.dvd_trans hq hd⟩)

private def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

private theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

private theorem fact_dvd {d n : Nat} (hd : 0 < d) (hle : d ≤ n) : d ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fact]
    by_cases h : d = n+1
    · subst d; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

theorem large_prime (K : Nat) :
    ∃ Q, Prime Q ∧ 120*(K+1)<Q ∧ Q%5≠0 ∧ Q^2%24=1 := by
  let n := 120*(K+1)
  have h := fact_pos n
  obtain ⟨Q,hq,hd⟩ := has_prime (n := fact n+1) (by omega)
  have h2 := hq.1
  have hlt : n < Q := by
    apply Classical.byContradiction
    intro hle
    have u := Nat.dvd_sub hd (fact_dvd (by omega : 0<Q) (by omega : Q≤n))
    rw [show fact n+1 - fact n = 1 by omega] at u
    have v := Nat.eq_one_of_dvd_one u
    omega
  have nd : ∀ d, 2 ≤ d → d ≤ 5 → Q%d ≠ 0 := by
    intro d lo hi e
    have v := hq.2 d (Nat.dvd_of_mod_eq_zero e)
    omega
  refine ⟨Q,hq,hlt,nd 5 (by decide) (by decide),?_⟩
  have q2 := nd 2 (by decide) (by decide)
  have q3 := nd 3 (by decide) (by decide)
  have table : (List.range 24).all (fun r => decide (r%2≠0 → r%3≠0 → r*r%24=1)) = true :=
    by decide +kernel
  have row := of_decide_eq_true (List.all_eq_true.mp table (Q%24)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  rw [Nat.pow_two,Nat.mul_mod]
  exact row (by omega) (by omega)

end DelayProof

-- Cutoff/Orbit.lean
namespace DelayProof

-- Pack consecutive residues (x,y) as x + 5*y. The newer residue becomes
-- the low digit after applying one step of the recurrence.
private def state (A B x y : Nat) : Nat → Nat
  | 0 => x + 5*y
  | n+1 =>
    let s := state A B x y n
    s / 5 + 5*((A*(s / 5)+B*(s%5))%5)

private def five (f : Nat → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4

-- Test all 5 choices of A, all 4 units B, and all 25 starting pairs.
private def check (a b : Nat) := b == 0 || five (fun x => five (fun y => state a b x y 120 % 5 == x))

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private theorem checked : five (fun a => five (check a)) = true := by decide +kernel

private theorem five_get {f : Nat → Bool} (h : five f = true) {i : Nat} (hi : i < 5) : f i = true := by
  simp only [five, Bool.and_eq_true] at h
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with e | e | e | e | e <;> subst i
  · exact h.1.1.1.1
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private theorem checked_get {A B x y : Nat} (ha : A < 5) (hb : B < 5)
    (hu : B ≠ 0) (hx : x < 5) (hy : y < 5) : state A B x y 120 % 5 = x := by
  have h := five_get (five_get checked ha) hb
  simp only [check, Bool.or_eq_true, beq_iff_eq, hu, false_or] at h
  exact eq_of_beq (five_get (five_get h hx) hy)

/-- Every invertible second-order linear recurrence modulo 5 returns
    to its starting value after 120 steps. -/
theorem period {A B : Nat} (ha : A < 5) (hb : B < 5) (hu : B ≠ 0)
    (f : Nat → Nat) (bound : ∀ n, f n < 5)
    (recurrence : ∀ n, f (n+2) = (A*f (n+1)+B*f n)%5) : f 120 = f 0 := by
  have encode (n : Nat) : state A B (f 0) (f 1) n = f n + 5*f (n+1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [state, ih]
      have lo := bound n
      change (f n + 5*f (n+1))/5 +
          5 * ((A*((f n + 5*f (n+1))/5)+B*((f n + 5*f (n+1))%5))%5) =
          f (n+1) + 5 * f (n+2)
      rw [show (f n + 5*f (n+1))/5 = f (n+1) by omega,
          show (f n + 5*f (n+1))%5 = f n by omega, recurrence n]
  have h := checked_get ha hb hu (bound 0) (bound 1)
  rw [encode] at h
  have := bound 120
  omega

end DelayProof

-- Cutoff/Return.lean

namespace DelayProof

/-- The two cases of Lovejoy–Ono (12) at multiples of Q, modulo five.
    u is the reduced scalar, v is -Q modulo five. -/
structure Transfer (A : Nat → Nat) (Q u v : Nat) : Prop where
  bound : ∀ n, A n < 5
  small : u < 5
  unit : v < 5 ∧ v ≠ 0
  start : ∀ x, x % Q ≠ 0 → A (Q^3*x) = (u*A (Q*x))%5
  step : ∀ x, A (Q^4*x) = (u*A (Q^2*x)+v*A x)%5

/-- The odd layer is killed away from Q, and the next layer recovers
    the original sequence, even on multiples of Q. -/
def Layers (A : Nat → Nat) (Q b : Nat) :=
  (∀ x, x%Q ≠ 0 → A (Q^b*x) = 0) ∧ (∀ x, A (Q^(b+1)*x) = A x)

private theorem next {A : Nat → Nat} {Q u v : Nat} (h : Transfer A Q u v) (e x : Nat) :
    A (Q^(e+4)*x) = (u*A (Q^(e+2)*x)+v*A (Q^e*x))%5 := by
  rw [Nat.add_comm e 4, Nat.add_comm e 2, Nat.pow_add, Nat.pow_add Q 2 e,
    Nat.mul_assoc, Nat.mul_assoc (Q^2), h.step]

theorem layers239 {A : Nat → Nat} {Q u v : Nat} (h : Transfer A Q u v) :
    Layers A Q 239 := by
  constructor
  · intro x hx
    let f : Nat → Nat := fun n => if n = 0 then 0 else A (Q^(2*n-1)*x)
    have bound : ∀ n, f n < 5 := by
      intro n
      unfold f
      split
      · decide
      · exact h.bound _
    have recu : ∀ n, f (n+2) = (u*f (n+1)+v*f n)%5 := by
      intro n
      cases n with
      | zero =>
        change A (Q^3*x) = (u*A (Q^1*x)+v*0)%5
        rw [Nat.pow_one, Nat.mul_zero, Nat.add_zero, h.start x hx]
      | succ n =>
        simp only [f, Nat.succ_ne_zero, ↓reduceIte]
        rw [show 2*(n+1+2)-1 = 2*(n+1)-1+4 by omega,
            show 2*(n+1+1)-1 = 2*(n+1)-1+2 by omega]
        exact next h _ _
    exact period h.small h.unit.1 h.unit.2 f bound recu
  · intro x
    let f := fun n => A (Q^(2*n)*x)
    have recu : ∀ n, f (n+2) = (u*f (n+1)+v*f n)%5 := by
      intro n
      unfold f
      rw [Nat.mul_add, Nat.mul_add 2 n 1]
      exact next h _ _
    have w := period h.small h.unit.1 h.unit.2 f (fun _ => h.bound _) recu
    change A (Q^240*x) = A (Q^0*x) at w
    simpa only [Nat.pow_zero, Nat.one_mul] using w

theorem layers3 {A : Nat → Nat} {Q : Nat} (h : Transfer A Q 0 1) : Layers A Q 3 := by
  constructor
  · intro x hx
    rw [h.start x hx, Nat.zero_mul]
  · intro x
    rw [h.step, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.mod_eq_of_lt (h.bound x)]
end DelayProof

-- Cutoff/Combine.lean

namespace DelayProof

-- A unit modulo 5 can be cancelled, checked on its four possible residues.
private theorem cancel5 {d t : Nat} (hd : d % 5 ≠ 0) :
    (d * t) % 5 = 0 ↔ t % 5 = 0 := by
  rw [Nat.mul_mod]
  have u : d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by omega
  rcases u with u | u | u | u <;> rw [u] <;> omega

theorem combine {d v n : Nat} (hd : d % 5 ≠ 0) (hv : d ∣ v) (h : 5^n ∣ v) :
    5^n * d ∣ v := by
  induction n generalizing v with
  | zero => simpa using hv
  | succ n ih =>
    obtain ⟨t, rfl⟩ := hv
    rw [Nat.pow_succ, Nat.mul_comm (5^n)] at h
    have ht : 5 ∣ t := by
      have h5 := Nat.dvd_trans (Nat.dvd_mul_right 5 (5^n)) h
      exact Nat.dvd_of_mod_eq_zero ((cancel5 hd).mp (Nat.mod_eq_zero_of_dvd h5))
    obtain ⟨w, rfl⟩ := ht
    rw [Nat.mul_left_comm d] at h
    have hw := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5) h
    rw [Nat.pow_succ, Nat.mul_comm (5^n) 5, Nat.mul_assoc, Nat.mul_left_comm d]
    exact Nat.mul_dvd_mul_left 5 (ih (Nat.dvd_mul_right d w) hw)

theorem scaled_zero {a z : Nat} :
    ((5^a * (3^(a-1)*z)) % 5^(a+1) = 0) ↔ z % 5 = 0 := by
  have hu : ∀ n : Nat, (3^n) % 5 ≠ 0 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_comm]
      exact fun h => ih ((cancel5 (by decide : 3 % 5 ≠ 0)).mp h)
  rw [Nat.pow_succ, ← Nat.dvd_iff_mod_eq_zero]
  exact Iff.trans ⟨Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0 < 5)),
    Nat.mul_dvd_mul_left (5^a)⟩ (Nat.dvd_iff_mod_eq_zero.trans (cancel5 (hu _)))

end DelayProof

-- Cutoff/NoCutoff.lean

namespace DelayProof

/-- The arithmetic consequences of three published inputs. A(n) is represented
    by the nonnegative residue of the coefficient of eta(24z)^19 modulo 5. -/
structure Inputs (p A : Nat → Nat) : Prop where
  leading : A 19 = 1
  -- Lovejoy–Ono, Corollary 3.2, reindexed by 24y = 5^a*s + 1.
  normalize : ∀ a s y : Nat, a%2 = 1 → 24*y = 5^a*s+1 →
    p y % 5^(a+1) = (5^a * (3^(a-1)*A s)) % 5^(a+1)
  -- Lovejoy–Ono, equation (12) on multiples of Q.
  transfer : ∀ Q, Prime Q → 120 < Q → ∃ u v, Transfer A Q u v
  -- Chen–Du–Hou–Sun, Theorem 4.1 with m=Q, k=b, r=1, ell=5.
  sieve : ∀ Q b : Nat, Prime Q → 120 < Q → 0 < b →
    ∃ a : Nat, a%2 = 1 ∧ ∀ x y : Nat, x%5 ≠ 0 →
      24*y = 5^a*Q^b*x+1 → Q^b ∣ p y

def FirstFailure (p : Nat → Nat) (m r j : Nat) : Prop :=
  2 ≤ m ∧ r < m ∧ (∀ k < j, p (m*k+r) % m = 0) ∧ p (m*j+r) % m ≠ 0

theorem test_iff {p A : Nat → Nat} (h : Inputs p A)
    {Q a b x y : Nat} (h5 : Q%5 ≠ 0) (ha : a%2 = 1)
    (e : 24*y = 5^a*Q^b*x+1) (div : Q^b ∣ p y) :
    p y % (5*(5^a*Q^b)) = 0 ↔ A (Q^b*x) % 5 = 0 := by
  have t := h.normalize a (Q^b*x) y ha (by rw [← Nat.mul_assoc]; exact e)
  have g : p y % 5^(a+1) = 0 ↔ A (Q^b*x) % 5 = 0 := by
    rw [t]; exact scaled_zero
  rw [← Nat.mul_assoc, Nat.mul_comm 5 (5^a), ← Nat.pow_succ, ← g,
      ← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun d => Nat.dvd_trans (Nat.dvd_mul_right _ _) d, combine (notfive h5) div⟩

theorem at_layer {p A : Nat → Nat} (h : Inputs p A) {Q b : Nat}
    (pr : Prime Q) (big : 120 < Q) (h5 : Q%5 ≠ 0) (h24 : Q^2%24=1)
    (hb : b%2 = 1) (lay : Layers A Q b) :
    ∃ a r, a%2 = 1 ∧ FirstFailure p (5*(5^a*Q^b)) r (19*Q/120) := by
  obtain ⟨a,ha,sieve⟩ := h.sieve Q b pr big (by omega)
  have npos : 1 < 5^a*Q^b := by
    have u := Nat.pow_le_pow_right (by decide : 0 < 5) (show 1 ≤ a by omega)
    have v := Nat.mul_le_mul_left (5^a) (Nat.pow_pos (n := b) (show 0 < Q by omega))
    rw [Nat.mul_one] at v
    omega
  obtain ⟨c,r,j,hc,hr,e,nz,_,hj⟩ :=
    choose_index (K := 0) big npos (index_mod ha hb h24) h5
  have iff_at (k : Nat) := test_iff h h5 ha (e k) (sieve _ _ (nz k) (e k))
  rw [show 19*Q/120 = j by omega]
  refine ⟨a,r,ha,by omega,hr,?_,?_⟩
  · intro k hk
    apply (iff_at k).mpr
    rw [lay.1 _ (before h5 h24 hj k hk)]
  · rw [Ne, iff_at, hj, Nat.mul_comm 19 Q, ← Nat.mul_assoc, ← Nat.pow_succ,
        lay.2, h.leading]
    decide

/-- The shorter exponent for primes 4 modulo 5 uses the special scalar in (12). -/
theorem exact_cube {p A : Nat → Nat} (h : Inputs p A) {Q : Nat}
    (pr : Prime Q) (big : 120 < Q) (h4 : Q%5 = 4) (h24 : Q^2%24=1)
    (scalar : Transfer A Q 0 1) :
    ∃ a r, a%2 = 1 ∧ FirstFailure p (5*(5^a*Q^3)) r (19*Q/120) := by
  exact at_layer h pr big (by omega) h24 (by decide) (layers3 scalar)

theorem exact_delay {p A : Nat → Nat} (h : Inputs p A) {Q : Nat}
    (pr : Prime Q) (big : 120 < Q) (h5 : Q%5 ≠ 0) (h24 : Q^2%24=1) :
    ∃ a r, a%2 = 1 ∧ FirstFailure p (5*(5^a*Q^239)) r (19*Q/120) := by
  obtain ⟨u,v,t⟩ := h.transfer Q pr big
  exact at_layer h pr big h5 h24 (by decide) (layers239 t)

theorem unbounded {p A : Nat → Nat} (h : Inputs p A) (K : Nat) :
    ∃ m r j, K < j ∧ FirstFailure p m r j := by
  obtain ⟨Q, pr, big, h5, h24⟩ := large_prime K
  obtain ⟨a,r,_,w⟩ := exact_delay h pr (by omega) h5 h24
  exact ⟨_, r, 19*Q/120, by omega, w⟩

theorem no_cutoff {p A : Nat → Nat} (h : Inputs p A) :
    ¬ ∃ K, Universal.Cutoff p K := by
  rintro ⟨K,cut⟩
  obtain ⟨m,r,j,hj,hm,hr,pass,fail⟩ := unbounded h K
  exact fail (cut m r hm hr (fun k hk => pass k (by omega)) j)

end DelayProof

-- Cutoff/FiniteReturn.lean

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

-- Cutoff/HeckeCycle.lean

namespace UniformReturn

private theorem cancel_add {x y z M : Nat} (h : (x+z)%M = (y+z)%M) : x%M = y%M := by
  by_cases h0 : M = 0
  · subst M; simp at *; exact h
  have aux (u : Nat) : ((u+z)%M+(M-z%M))%M = u%M := by
    rw [← Nat.add_mod_mod u z M, Nat.mod_add_mod]
    rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt z (show 0 < M by omega))), Nat.add_mod_right]
  rw [← aux x, h, aux]

private theorem cancel_pow {M x y n : Nat} (hu : M%5 ≠ 0)
    (h : (5^n*x)%M = (5^n*y)%M) : x%M = y%M := by
  have oneWay (a b : Nat) (ab : b ≤ a) (e : (5^n*a)%M = (5^n*b)%M) : a%M = b%M := by
    have div : M ∣ 5^n*(a-b) := by
      rw [Nat.mul_sub]
      have s := Nat.mod_add_div (5^n*a) M
      have t := Nat.mod_add_div (5^n*b) M
      rw [← s, ← t, e, Nat.add_sub_add_left, ← Nat.mul_sub]
      exact Nat.dvd_mul_right _ _
    have both := DelayProof.combine hu div (Nat.dvd_mul_right (5^n) (a-b))
    obtain ⟨k,hk⟩ := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0 < 5)) both
    rw [show a = M*k+b by omega, Nat.mul_add_mod]
  rcases Nat.le_total y x with l|l
  · exact oneWay x y l h
  · exact (oneWay y x l h.symm).symm

/-- A finite family of series modulo M closed under T(25) on indices divisible
    by five. The last term has multiplier 5^weight. No period is assumed. -/
structure Space (M : Nat) where
  size : Nat
  coeff : Fin size → Nat → Fin M
  root : Fin size
  T : Fin size → Fin size
  weight : Nat
  stable : ∀ i n, 0 < n →
    (coeff (T i) (5*n)).val =
      ((coeff i (125*n)).val + 5^weight *
        (if n%5 = 0 then (coeff i (n/5)).val else 0))%M

namespace Space
variable {M : Nat} (S : Space M)

abbrev UnitIndex := {x : Nat // x%5 ≠ 0}
def zero (pos : 0 < M) : Fin M := ⟨0,pos⟩

def row (pos : 0 < M) (x : UnitIndex) (n : Nat) (i : Fin S.size) : Fin M :=
  if n = 0 then zero pos else S.coeff i (5^(2*n-1)*x.val)

theorem rule (pos : 0 < M) (x : UnitIndex) (n : Nat) (i : Fin S.size) :
    (S.row pos x (n+1) (S.T i)).val =
    ((S.row pos x (n+2) i).val + 5^S.weight * (S.row pos x n i).val)%M := by
  have xp : 0 < x.val := by have := x.property; omega
  cases n with
  | zero =>
    have h := S.stable i x.val xp
    rw [if_neg x.property] at h
    exact h
  | succ n =>
    let y := 5^(2*n+1)*x.val
    have hp : 0 < y := Nat.mul_pos (Nat.pow_pos (by decide)) xp
    have h := S.stable i (5*y) (by omega)
    rw [if_pos (Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right 5 y)), Nat.mul_div_cancel_left _ (by decide)] at h
    have e (j : Nat) : S.row pos x (j+1) i = S.coeff i (5^(2*j+1)*x.val) := by
      simp [row,show 2*(j+1)-1=2*j+1 by omega]
    rw [e (n+1+1),e n]
    have sh : S.row pos x (n+1+1) (S.T i) = S.coeff (S.T i) (5*(5*y)) := by
      simp only [row, Nat.succ_ne_zero, ↓reduceIte]
      rw [show 2*(n+1+1)-1 = 2+(2*n+1) by omega,Nat.pow_add,Nat.mul_assoc]
      change S.coeff _ (5^2*y) = _
      rw [← Nat.mul_assoc 5 5]
    rw [sh, show 2*(n+1+1)+1 = 4+(2*n+1) by omega,Nat.pow_add,Nat.mul_assoc]
    rw [← Nat.mul_assoc 125 5] at h
    exact h

/-- The exponent is chosen once for every index prime to 5. -/
theorem oddExponent (hu : M%5 ≠ 0) :
    ∃ a : Nat, a%2 = 1 ∧ ∀ x : Nat, x%5 ≠ 0 → (S.coeff S.root (5^a*x)).val = 0 := by
  have pos : 0 < M := by omega
  let V := Fin S.size → Fin M
  let z : V := fun _ => zero pos
  have vl : Listed V := maps (fin S.size) (fin M) (zero pos)
  let s : UnitIndex → Nat → V × V := fun x n => (S.row pos x n, S.row pos x (n+1))
  have fw (x y : UnitIndex) (n : Nat) (h : s x n = s y n) :
      s x (n+1) = s y (n+1) := by
    obtain ⟨e,g⟩ := Prod.mk.inj h
    refine Prod.ext g ?_
    change S.row pos x (n+2) = S.row pos y (n+2)
    funext i
    have r := S.rule pos x n i
    rw [e,g,S.rule] at r
    have v := cancel_add r
    rw [Nat.mod_eq_of_lt (Fin.isLt _), Nat.mod_eq_of_lt (Fin.isLt _)] at v
    exact Fin.ext v.symm
  have bw (x : UnitIndex) (i j : Nat) (h : s x (i+1) = s x (j+1)) :
      s x i = s x j := by
    obtain ⟨e,g⟩ := Prod.mk.inj h
    refine Prod.ext ?_ e
    change S.row pos x i = S.row pos x j
    funext k
    have r := S.rule pos x i k
    rw [e,g,S.rule] at r
    rw [Nat.add_comm, Nat.add_comm (S.row pos x (j+2) k).val] at r
    have v := cancel_pow hu (cancel_add r)
    rw [Nat.mod_eq_of_lt (Fin.isLt _), Nat.mod_eq_of_lt (Fin.isLt _)] at v
    exact Fin.ext v.symm
  obtain ⟨t,ret⟩ := simultaneous (prod vl vl) (z,z) s fw bw
  refine ⟨2*(t+1)-1,by omega,?_⟩
  intro x hx
  have v := congrFun (Prod.mk.inj (ret ⟨x,hx⟩)).1 S.root
  exact congrArg Fin.val v

end Space
end UniformReturn

-- Cutoff/Ordinary.lean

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

-- Cutoff/Bridge.lean

namespace Ordinary
open DelayProof UniformReturn

/-- Lovejoy–Ono, Corollary 3.2, odd exponent case. -/
def OddSection : Prop :=
  ∀ a n : Nat, a%2 = 1 →
    p (5^a*n + (19*5^a+1)/24) % 5^(a+1) =
      (5^a*(3^(a-1)*A (24*n+19))) % 5^(a+1)

/-- Newman's eigenform identity at multiples of Q. The middle symbol vanishes.
    Only the residue of the eigenvalue is needed. -/
def EtaHecke : Prop :=
  ∀ Q, Prime Q → 120 < Q → ∃ lam : Nat, ∀ s : Nat, 0 < s → Q ∣ s →
    (A (Q^2*s) + Q^17 * (if s%(Q^2) = 0 then A (s/(Q^2)) else 0))%5 =
      (lam*A s)%5

/-- The partition section is represented in a finite T(25)-stable family
    modulo each prime power. No vanishing progression or exponent is assumed. -/
def SectionSpace : Prop :=
  ∀ Q b : Nat, Prime Q → 120 < Q → 0 < b →
    ∃ S : Space (Q^b), ∀ n y, 24*y = Q^b*n+1 →
      (S.coeff S.root n).val = p y % (Q^b)

private theorem odd5 {a : Nat} (h : a%2=1) : 5^a%24 = 5 := by
  have aux (k : Nat) : 5^(2*k)%24 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih]
  rw [show a = 2*(a/2)+1 by omega,Nat.pow_add,Nat.mul_mod,aux]

theorem reindex (h : OddSection) (a s y : Nat) (ha : a%2 = 1) (hy : 24*y = 5^a*s+1) :
    p y % 5^(a+1) = (5^a*(3^(a-1)*A s))%5^(a+1) := by
  have mod24 : (5^a*s+1)%24 = 0 := by rw [← hy, Nat.mul_mod_right]
  rw [Nat.add_mod, Nat.mul_mod, odd5 ha] at mod24
  have hs : s = 24*(s/24)+19 := by omega
  have e : y = 5^a*(s/24) + (19*5^a+1)/24 := by
    rw [hs,Nat.mul_add,Nat.mul_left_comm (5^a) 24,Nat.mul_comm (5^a) 19] at hy
    omega
  rw [e,h a _ ha,← hs]

private theorem nonfive {Q : Nat} (hq : Prime Q) (big : 120 < Q) : Q%5 ≠ 0 := by
  intro z
  have := hq.2 5 (Nat.dvd_of_mod_eq_zero z)
  omega

private theorem move_term {a b c d : Nat} (ha : a < 5)
    (h : (a + c*d)%5 = b%5) : a = (b%5 + (5-c%5)*d)%5 := by
  rw [← h, Nat.mod_add_mod, Nat.add_assoc,
      ← Nat.add_mul]
  have hc5 : c+(5-c%5) = 5*(c/5+1) := by omega
  rw [hc5,Nat.mul_assoc,Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]

theorem transfer (h : EtaHecke) (Q : Nat) (pr : Prime Q) (big : 120 < Q) :
    ∃ u v, Transfer A Q u v := by
  obtain ⟨lam,t⟩ := h Q pr big
  have unit := notfive (b := 17) (nonfive pr big)
  have pos : 0 < Q := by omega
  have pos2 : 0 < Q^2 := Nat.pow_pos pos
  refine ⟨lam%5,5-Q^17%5,bounded,by omega,⟨by omega,by omega⟩,?_,?_⟩
  · intro x hx
    have he := t (Q*x) (Nat.mul_pos pos (by apply Nat.pos_of_ne_zero; intro hz; simp [hz] at hx)) (Nat.dvd_mul_right Q x)
    have nz : (Q*x)%(Q^2) ≠ 0 := by
      rw [Nat.pow_two,Nat.mul_mod_mul_left]
      exact Nat.ne_of_gt (Nat.mul_pos pos (by apply Nat.pos_of_ne_zero; intro hz; simp [hz] at hx))
    rw [if_neg nz,Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (bounded _)] at he
    rw [Nat.mod_mul_mod,Nat.pow_succ Q 2,Nat.mul_assoc,he]
  · intro x
    by_cases hx : x = 0
    · subst x; simp [A_zero]
    have he := t (Q^2*x) (Nat.mul_pos pos2 (by omega))
      (Nat.dvd_trans (by rw [Nat.pow_two]; exact Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
    rw [if_pos (Nat.mul_mod_right _ _),Nat.mul_div_cancel_left _ pos2] at he
    rw [show Q^4 = Q^2*Q^2 from Nat.pow_add Q 2 2, Nat.mul_assoc,
        move_term (bounded _) he, ← Nat.mod_mul_mod lam (A (Q^2*x)) 5, Nat.mod_add_mod]

theorem sieve (h : SectionSpace) (Q b : Nat) (pr : Prime Q) (big : 120 < Q) (hb : 0 < b) :
    ∃ a : Nat, a%2 = 1 ∧ ∀ x y : Nat, x%5 ≠ 0 →
      24*y = 5^a*Q^b*x+1 → Q^b ∣ p y := by
  obtain ⟨S,e⟩ := h Q b pr big hb
  obtain ⟨a,ha,w⟩ := S.oddExponent (notfive (nonfive pr big))
  refine ⟨a,ha,?_⟩
  intro x y hx hy
  rw [Nat.mul_comm (5^a),Nat.mul_assoc] at hy
  exact Nat.dvd_of_mod_eq_zero ((e _ _ hy).symm.trans (w x hx))

theorem bridge (o : OddSection) (e : EtaHecke) (s : SectionSpace) :
    Inputs p A := ⟨leading, reindex o, transfer e, sieve s⟩

theorem arbitrarily_late (o : OddSection) (e : EtaHecke) (s : SectionSpace) (K : Nat) :
    ∃ m r j, K < j ∧ FirstFailure p m r j :=
  DelayProof.unbounded (bridge o e s) K

theorem no_cutoff (o : OddSection) (e : EtaHecke) (s : SectionSpace) :
    ¬ ∃ K, Universal.Cutoff p K :=
  DelayProof.no_cutoff (bridge o e s)

end Ordinary

-- Cutoff/ShortReturn.lean

namespace ShortReturn
open DelayProof

/-- Only zero versus nonzero matters. The first row of the transition
matrix returns to its initial line in at most six steps. -/
def steps (u v : Nat) : Nat :=
  [2, 2, 2, 2, 5, 4, 6, 3, 3, 6, 4, 5, 3, 6, 4, 5, 5, 4, 6, 3][4*u+(v-1)]?.getD 0

private def state (A B x y : Nat) : Nat → Nat
  | 0 => x + 5*y
  | n+1 =>
    let s := state A B x y n
    s / 5 + 5*((A*(s / 5)+B*(s%5))%5)

private def five (f : Nat → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4


private def check (u v : Nat) := v == 0 ||
  (2 ≤ steps u v && steps u v ≤ 6 &&
    five (fun x => five (fun y =>
      (state u v x y (steps u v) % 5 == 0) == (x == 0))))

private theorem checked : five (fun u => five (check u)) = true := by decide +kernel

private theorem five_get {f : Nat → Bool} (h : five f = true) {i : Nat} (hi : i < 5) : f i = true := by
  simp only [five, Bool.and_eq_true] at h
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with e | e | e | e | e <;> subst i
  · exact h.1.1.1.1
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2


theorem certificate {u v : Nat} (hu : u < 5) (hv : v < 5) (nz : v ≠ 0) :
    2 ≤ steps u v ∧ steps u v ≤ 6 ∧ ∀ x y : Nat, x < 5 → y < 5 →
      (state u v x y (steps u v) % 5 = 0 ↔ x = 0) := by
  have h := five_get (five_get checked hu) hv
  simp only [check, Bool.or_eq_true, beq_iff_eq, nz, false_or, Bool.and_eq_true,
    decide_eq_true_eq] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro x y hx hy
  have e := eq_of_beq (five_get (five_get h.2 hx) hy)
  simpa using congrArg (fun b : Bool => b = true) e

theorem period {A B : Nat} (ha : A < 5) (hb : B < 5) (hu : B ≠ 0)
    (f : Nat → Nat) (bound : ∀ n, f n < 5)
    (recurrence : ∀ n, f (n+2) = (A*f (n+1)+B*f n)%5) : f (steps A B) = 0 ↔ f 0 = 0 := by
  have encode (n : Nat) : state A B (f 0) (f 1) n = f n + 5*f (n+1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [state, ih]
      have lo := bound n
      change (f n + 5*f (n+1))/5 +
          5 * ((A*((f n + 5*f (n+1))/5)+B*((f n + 5*f (n+1))%5))%5) =
          f (n+1) + 5 * f (n+2)
      rw [show (f n + 5*f (n+1))/5 = f (n+1) by omega,
          show (f n + 5*f (n+1))%5 = f n by omega, recurrence n]

  have h := (certificate ha hb hu).2.2 _ _ (bound 0) (bound 1)
  rw [encode] at h
  have := bound (steps A B)
  omega

private theorem next {A : Nat → Nat} {Q u v : Nat} (h : Transfer A Q u v) (e x : Nat) :
    A (Q^(e+4)*x) = (u*A (Q^(e+2)*x)+v*A (Q^e*x))%5 := by
  rw [Nat.add_comm e 4, Nat.add_comm e 2, Nat.pow_add, Nat.pow_add Q 2 e,
    Nat.mul_assoc, Nat.mul_assoc (Q^2), h.step]


theorem layers {A : Nat → Nat} {Q u v : Nat} (h : Transfer A Q u v) :
    ∃ b, b % 2 = 1 ∧ b ≤ 11 ∧
      (∀ x, x % Q ≠ 0 → A (Q^b*x) = 0) ∧ (∀ x, A (Q^(b+1)*x) = 0 ↔ A x = 0) := by
  obtain ⟨lo,hi,_⟩ := certificate h.small h.unit.1 h.unit.2
  refine ⟨2*steps u v-1,by omega,by omega,?_,?_⟩
  · intro x hx
    let f : Nat → Nat := fun n => if n = 0 then 0 else A (Q^(2*n-1)*x)
    have bound : ∀ n, f n < 5 := by
      intro n
      unfold f
      split
      · decide
      · exact h.bound _
    have recu : ∀ n, f (n+2) = (u*f (n+1)+v*f n)%5 := by
      intro n
      cases n with
      | zero =>
        change A (Q^3*x) = (u*A (Q^1*x)+v*0)%5
        rw [Nat.pow_one, Nat.mul_zero, Nat.add_zero, h.start x hx]
      | succ n =>
        simp only [f, Nat.succ_ne_zero, ↓reduceIte]
        rw [show 2*(n+1+2)-1 = 2*(n+1)-1+4 by omega,
            show 2*(n+1+1)-1 = 2*(n+1)-1+2 by omega]
        exact next h _ _
    have w := (period h.small h.unit.1 h.unit.2 f bound recu).mpr rfl
    simpa only [f, if_neg (show steps u v ≠ 0 by omega)] using w
  · intro x
    let f := fun n => A (Q^(2*n)*x)
    have recu : ∀ n, f (n+2) = (u*f (n+1)+v*f n)%5 := by
      intro n
      unfold f
      rw [Nat.mul_add, Nat.mul_add 2 n 1]
      exact next h _ _
    have w := period h.small h.unit.1 h.unit.2 f (fun _ => h.bound _) recu

    rw [show 2*steps u v-1+1 = 2*steps u v by omega]
    simpa only [f, Nat.mul_zero, Nat.pow_zero, Nat.one_mul] using w

theorem shorter {p A : Nat → Nat} (h : Inputs p A) {Q : Nat}
    (pr : Prime Q) (big : 120 < Q) (h5 : Q%5 ≠ 0) (h24 : Q^2%24=1) :
    ∃ b a r, b ≤ 11 ∧ b%2 = 1 ∧ a%2 = 1 ∧ FirstFailure p (5*(5^a*Q^b)) r (19*Q/120) := by
  obtain ⟨u,v,t⟩ := h.transfer Q pr big
  obtain ⟨b,hb,small,off,onQ⟩ := layers t
  obtain ⟨a,ha,sieve⟩ := h.sieve Q b pr big (by omega)
  have npos : 1 < 5^a*Q^b := by
    have u := Nat.pow_le_pow_right (by decide : 0 < 5) (show 1 ≤ a by omega)
    have v := Nat.mul_le_mul_left (5^a) (Nat.pow_pos (n := b) (show 0 < Q by omega))
    rw [Nat.mul_one] at v
    omega
  obtain ⟨c,r,j,hc,hr,e,nz,_,hj⟩ :=
    choose_index (K := 0) big npos (index_mod ha hb h24) h5
  have iff_at (k : Nat) := test_iff h h5 ha (e k) (sieve _ _ (nz k) (e k))
  rw [show 19*Q/120 = j by omega]
  refine ⟨b,a,r,small,hb,ha,by omega,hr,?_,?_⟩
  · intro k hk
    apply (iff_at k).mpr
    rw [off _ (before h5 h24 hj k hk)]
  · rw [Ne, iff_at, hj, Nat.mul_comm 19 Q, ← Nat.mul_assoc, ← Nat.pow_succ,
        Nat.mod_eq_of_lt (t.bound _), onQ, h.leading]
    decide


theorem partition_delay (o : Ordinary.OddSection) (e : Ordinary.EtaHecke)
    (s : Ordinary.SectionSpace) (K : Nat) :
    ∃ Q b a r, Prime Q ∧ b ≤ 11 ∧ b%2 = 1 ∧ a%2 = 1 ∧ K < 19*Q/120 ∧
      FirstFailure Ordinary.p (5*(5^a*Q^b)) r (19*Q/120) := by
  obtain ⟨Q,pr,big,h5,h24⟩ := large_prime K
  obtain ⟨b,a,r,small,hb,ha,fail⟩ := shorter (Ordinary.bridge o e s) pr (by omega) h5 h24
  exact ⟨Q,b,a,r,pr,small,hb,ha,by omega,fail⟩

end ShortReturn

-- Cutoff/EulerBridge.lean

namespace Ordinary

/-- Generating series represented by their integer coefficients. -/
abbrev Series := Nat → Int

def boundedSeries (b : Nat) : Series := fun n => (enumerate n b n).length

def strip (j : Nat) (f : Series) : Series :=
  fun n => f n - if j ≤ n then f (n-j) else 0

/-- Multiply by (1-X^b) down to (1-X) in descending order. -/
def euler : Nat → Series → Series
  | 0, f => f
  | b+1, f => euler b (strip (b+1) f)

private theorem fuel_invariant (n b t : Nat) (ht : n ≤ t) :
    enumerate t b n = enumerate n b n := by
  induction n using Nat.strongRecOn generalizing b t with
  | ind n ih =>
    cases n with
    | zero => cases t <;> simp [enumerate]
    | succ n =>
      cases t with
      | zero => omega
      | succ t =>
        simp only [enumerate, Nat.succ_ne_zero, ↓reduceIte]
        congr 1
        funext i
        rw [ih (n+1-(i+1)) (by omega) (i+1) t (by omega),
            ih (n+1-(i+1)) (by omega) (i+1) n (by omega)]

theorem strip_largest (b : Nat) :
    strip (b+1) (boundedSeries (b+1)) = boundedSeries b := by
  funext n
  unfold strip boundedSeries
  cases n with
  | zero => simp [enumerate]
  | succ n =>
    by_cases hb : b+1 ≤ n+1
    · rw [if_pos hb, enumerate]; conv => rhs; rw [enumerate]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.min_eq_left hb,
        Nat.min_eq_left (show b ≤ n+1 by omega), List.range_succ,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append, List.length_map]
      rw [fuel_invariant (n+1-(b+1)) (b+1) n (by omega)]
      omega
    · rw [if_neg hb, enumerate]; conv => rhs; rw [enumerate]
      simp only [Nat.min_eq_right (show n+1 ≤ b+1 by omega),
        Nat.min_eq_right (show n+1 ≤ b by omega), Int.sub_zero]

theorem finite_inverse (b : Nat) :
    euler b (boundedSeries b) = fun n => if n = 0 then 1 else 0 := by
  induction b with
  | zero =>
    funext n
    cases n <;> simp [euler,boundedSeries,enumerate]
  | succ b ih => rw [euler,strip_largest,ih]

theorem local_euler (b n : Nat) {f g : Series} (h : ∀ k ≤ n, f k = g k) :
    euler b f n = euler b g n := by
  induction b generalizing f g with
  | zero => exact h n (Nat.le_refl n)
  | succ b ih =>
    rw [euler,euler]
    apply ih
    intro k hk
    simp only [strip,h k hk,h (k-(b+1)) (by omega)]

/-- Euler's inverse product at every truncation deep enough for coefficient n. -/
theorem partition_inverse (b n : Nat) (hn : n ≤ b) :
    euler b (fun k => p k) n = if n = 0 then 1 else 0 := by
  have h : ∀ k ≤ n, (p k : Int) = boundedSeries b k := by
    intro k hk
    cases k with
    | zero => simp [p,partitions,enumerate,boundedSeries]
    | succ k =>
      unfold p partitions boundedSeries
      rw [enumerate]; conv => rhs; rw [enumerate]
      simp only [Nat.min_self,Nat.min_eq_right (show k+1 ≤ b by omega)]
  rw [local_euler b n h,finite_inverse]

def IsInverse (f : Series) : Prop :=
  ∀ n, euler n f n = if n = 0 then 1 else 0

theorem diagonal (n b : Nat) (f g : Series) (h : ∀ k < n, f k = g k) :
    euler b f n - euler b g n = f n - g n := by
  induction b generalizing f g with
  | zero => rfl
  | succ b ih =>
    have h' : ∀ k < n, strip (b+1) f k = strip (b+1) g k := by
      intro k hk
      simp only [strip,h k hk,h (k-(b+1)) (by omega)]
    rw [euler,euler,ih _ _ h']
    unfold strip
    split
    · rw [h (n-(b+1)) (by omega)]; omega
    · omega

/-- Any formal inverse from a q-series proof has the combinatorial coefficients. -/
theorem inverse_unique (f : Series) (h : IsInverse f) : f = fun n => (p n : Int) := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have d := diagonal n n f (fun i => p i) ih
    rw [h n, partition_inverse n n (Nat.le_refl n)] at d
    dsimp only at d
    omega

theorem spec (f : Series) : IsInverse f ↔ f = fun n => (p n : Int) := by
  refine ⟨inverse_unique f,?_⟩
  rintro rfl n
  exact partition_inverse n n (Nat.le_refl n)
end Ordinary

-- Cutoff/Repeat.lean

namespace DelayProof

private theorem pow_reduce (x a m : Nat) : x^a%m = (x%m)^a%m := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mul_mod]
private theorem unit240 {Q : Nat} (h5 : Q%5 ≠ 0) (h24 : Q^2%24 = 1) :
    Q^240%120 = 1 := by
  have t : Q^4%5 = 1 := by
    rw [pow_reduce]
    have h : Q%5 = 1 ∨ Q%5 = 2 ∨ Q%5 = 3 ∨ Q%5 = 4 := by omega
    rcases h with h|h|h|h <;> rw [h] <;> decide
  have z : Q^4%24 = 1 := by
    rw [show Q^4 = Q^2*Q^2 from Nat.pow_add Q 2 2, Nat.mul_mod,h24]
  have w : Q^4%120 = 1 := by omega
  rw [show Q^240 = (Q^4)^60 from Nat.pow_mul Q 4 60, pow_reduce,w,Nat.one_pow]

theorem repeat_index {Q c k : Nat} (big : 120 < Q) (hc : c < 120)
    (nz : (120*k+c)%5 ≠ 0) (h5 : Q%5 ≠ 0) (h24 : Q^2%24 = 1) :
    ∃ l > k, 120*l+c = Q^240*(120*k+c) := by
  have e : Q^240*(120*k+c)%120 = c := by
    rw [Nat.mul_mod, unit240 h5 h24, Nat.mul_add_mod, Nat.mod_eq_of_lt hc, Nat.one_mul,
      Nat.mod_eq_of_lt hc]
  have h : 1 < Q^240 := by
    have d := Nat.pow_le_pow_right (by omega : 0 < Q) (by decide : 1 ≤ 240)
    rw [Nat.pow_one] at d
    omega
  have u := Nat.mul_lt_mul_of_pos_right h (show 0 < 120*k+c by omega)
  rw [Nat.one_mul] at u
  exact ⟨Q^240*(120*k+c)/120,by omega,by omega⟩

theorem recurrent {p A : Nat → Nat} (h : Inputs p A) (K : Nat) :
    ∃ m r j, K < j ∧ FirstFailure p m r j ∧
      ∀ k, ∃ l > k, (p (m*l+r)%m = 0 ↔ p (m*k+r)%m = 0) := by
  obtain ⟨Q,pr,gt,h5,h24⟩ := large_prime K
  have big : 120 < Q := by omega
  obtain ⟨u,v,t⟩ := h.transfer Q pr big
  have lay := layers239 t
  obtain ⟨a,ha,sieve⟩ := h.sieve Q 239 pr big (by decide)
  have npos : 1 < 5^a*Q^239 := by
    have d := Nat.pow_le_pow_right (by decide : 0 < 5) (show 1 ≤ a by omega)
    have w := Nat.mul_le_mul_left (5^a) (Nat.pow_pos (n := 239) (show 0 < Q by omega))
    rw [Nat.mul_one] at w
    omega
  obtain ⟨c,r,j,hc,hr,e,nz,_,hj⟩ :=
    choose_index (K := 0) big npos (index_mod ha (by decide : 239%2=1) h24) h5
  have iff_at (k : Nat) := test_iff h h5 ha (e k) (sieve _ _ (nz k) (e k))
  refine ⟨_,r,j,by omega,⟨?_,hr,?_,?_⟩,?_⟩
  · omega
  · intro k hk
    apply (iff_at k).mpr
    rw [lay.1 _ (before h5 h24 hj k hk)]
  · rw [Ne, iff_at, hj, Nat.mul_comm 19 Q, ← Nat.mul_assoc, ← Nat.pow_succ,
        lay.2, h.leading]
    decide
  · intro k
    obtain ⟨l,lt,eq⟩ := repeat_index big hc (nz k) h5 h24
    refine ⟨l,lt,?_⟩
    rw [iff_at,iff_at,eq,Nat.mul_left_comm (Q^239) (Q^240),lay.2]

theorem infinite_failures {p A : Nat → Nat} (h : Inputs p A) (K : Nat) :
    ∃ m r j, K < j ∧ FirstFailure p m r j ∧ ∀ B, ∃ l ≥ B, p (m*l+r)%m ≠ 0 := by
  obtain ⟨m,r,j,hj,w,f⟩ := recurrent h K
  refine ⟨m,r,j,hj,w,?_⟩
  intro B
  induction B with
  | zero => exact ⟨j,Nat.zero_le _,w.2.2.2⟩
  | succ B ih =>
    obtain ⟨k,hk,bad⟩ := ih
    obtain ⟨l,lt,e⟩ := f k
    exact ⟨l,by omega,fun z => bad (e.mp z)⟩

end DelayProof

theorem Ordinary.infinite_failures (o : Ordinary.OddSection) (e : Ordinary.EtaHecke)
    (s : Ordinary.SectionSpace) (K : Nat) :
    ∃ m r j, K < j ∧ DelayProof.FirstFailure Ordinary.p m r j ∧
      ∀ B, ∃ l ≥ B, Ordinary.p (m*l+r)%m ≠ 0 :=
  DelayProof.infinite_failures (Ordinary.bridge o e s) K

#print Universal.Cutoff
#print Ordinary.OddSection
#print Ordinary.EtaHecke
#print UniformReturn.Space
#print Ordinary.SectionSpace
#check Ordinary.enumeration
#check UniformReturn.Space.oddExponent
#check Ordinary.arbitrarily_late
#check Ordinary.no_cutoff
#print axioms Ordinary.no_cutoff
#check ShortReturn.period
#check ShortReturn.partition_delay
#print axioms ShortReturn.partition_delay
#check Ordinary.spec
#print axioms Ordinary.spec
#check Ordinary.infinite_failures
#print axioms Ordinary.infinite_failures
