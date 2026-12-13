import Std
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
