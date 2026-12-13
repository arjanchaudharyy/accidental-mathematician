import Prediction.Cauchy

namespace PartitionFilter.LogD
open Ordinary

def Ends (L : Nat) (f : Series) := ∀ i > L, f i % 2 = 0

theorem mul_even (f g : Series) (n : Nat)
    (h : ∀ i ≤ n, (f i * g (n-i))%2=0) : mul f g n % 2=0 := by
  induction n generalizing f with
  | zero => exact h 0 (Nat.le_refl _)
  | succ n ih =>
    rw [mul]
    have x := h 0 (Nat.zero_le _)
    rw [Nat.sub_zero] at x
    have y : mul (tl f) g n % 2 = 0 := by
      apply ih
      intro i hi
      have z := h (i+1) (by omega)
      rw [Nat.succ_sub_succ_eq_sub] at z
      exact z
    omega

theorem mul_tail_even (f g : Series) (n : Nat)
    (h : ∀ i, 0 < i → i ≤ n → (f i * g (n-i))%2=0) :
    mul f g n % 2=(f 0*g n)%2 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [mul]
    have y : mul (tl f) g n % 2 = 0 := by
      apply mul_even
      intro i hi
      have z := h (i+1) (by omega) (by omega)
      rw [Nat.succ_sub_succ_eq_sub] at z
      exact z
    omega

theorem ends_mul {L K : Nat} {f g : Series} (hf : Ends L f) (hg : Ends K g) :
    Ends (L+K) (mul f g) := by
  intro n hn
  apply mul_even
  intro i hi
  rw [Int.mul_emod]
  by_cases h : L < i
  · simp [hf i h]
  · simp [hg (n-i) (by omega)]

theorem ends_deriv {L : Nat} {f : Series} (hf : Ends L f) : Ends L (deriv f) := by
  intro i hi
  unfold deriv
  rw [Int.mul_emod,hf i hi]
  simp

end PartitionFilter.LogD
