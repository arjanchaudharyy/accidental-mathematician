import Research.Ordinary
import Research.HeckeCycle
import Research.NoCutoff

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
