import Research.Universal
import Research.Index
import Research.Return
import Research.Combine
import Research.Prime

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
