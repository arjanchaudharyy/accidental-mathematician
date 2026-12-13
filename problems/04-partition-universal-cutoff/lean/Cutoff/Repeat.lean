import Cutoff.Bridge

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
