import Std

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
