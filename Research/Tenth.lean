import Research.ParityRun
import Research.Delay

namespace Universal
open PartitionBits

-- Coefficients computed from Jacobi's identity modulo two.
def parityAt (n : Nat) := dot trimmed n 5352

theorem run_get {b t : Nat} (h : run b t = true) (i : Nat) (u : i < t) :
    dot b (1434818*i+1404926) 5352 = 0 := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [run, Bool.and_eq_true] at h
    by_cases hi : i = t
    · subst i; exact eq_of_beq h.1
    · exact ih h.2 (by omega)

theorem parities :
    (∀ i < 9, parityAt (1434818*i+1404926) = 0) ∧ parityAt 14318288 = 1 := by
  have h := computed
  rw [ok, Bool.and_eq_true] at h
  exact ⟨run_get h.1, eq_of_beq h.2⟩

-- Jacobi/Frobenius bridge and the classical prime-power results are external.
def JacobiPrefix (p : Nat → Nat) := ∀ n ≤ 14318288, p n % 2 = parityAt n
def ClassicalPowers (p : Nat → Nat) :=
  (∀ k, p (49*k+47) % 49 = 0) ∧ (∀ k, p (14641*k+14031) % 14641 = 0)

theorem odd_part {p : Nat → Nat} (h : ClassicalPowers p) (k : Nat) :
    717409 ∣ p (1434818*k+1404926) := by
  have a : p (1434818*k+1404926) % 49 = 0 := by
    rw [show 1434818*k+1404926 = 49*(29282*k+28671)+47 by omega]
    exact h.1 _
  have b : p (1434818*k+1404926) % 14641 = 0 := by
    rw [show 1434818*k+1404926 = 14641*(98*k+95)+14031 by omega]
    exact h.2 _
  apply Nat.dvd_of_mod_eq_zero
  omega

theorem nine_pass {p : Nat → Nat} (j : JacobiPrefix p) (h : ClassicalPowers p) :
    (∀ i < 9, p (1434818*i+1404926) % 1434818 = 0) ∧
    p 14318288 % 1434818 = 717409 := by
  constructor
  · intro i hi
    apply (twice (by decide) (odd_part h i)).mpr
    rw [j _ (by omega)]
    exact parities.1 i hi
  · have a := odd_part h 9
    change 717409 ∣ p 14318288 at a
    have b := j 14318288 (by decide)
    rw [parities.2] at b
    have ne : p 14318288 % 1434818 ≠ 0 := by
      intro z
      have v := (twice (by decide) a).mp z
      rw [b] at v
      contradiction
    clear b
    omega

theorem at_least_ten {p : Nat → Nat} (j : JacobiPrefix p) (h : ClassicalPowers p)
    {K : Nat} (c : Cutoff p K) : 10 ≤ K := by
  obtain ⟨pass,fail⟩ := nine_pass j h
  by_cases u : K ≤ 9
  · have a := c 1434818 1404926 (by decide) (by decide)
      (fun i hi => pass i (by omega)) 9
    change p 14318288 % 1434818 = 0 at a
    omega
  · omega
end Universal
