import Std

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
