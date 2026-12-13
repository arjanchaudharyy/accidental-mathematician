import Research.Orbit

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
