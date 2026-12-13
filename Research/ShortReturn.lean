import Research.Bridge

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
