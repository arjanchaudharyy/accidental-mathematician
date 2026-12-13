import Prediction.Cauchy

namespace PartitionFilter.LogD
open Ordinary

/-- Terms of an odd coefficient of a square are paired off without a diagonal. -/
theorem square_even (f : Series) (n : Nat) (h : n%2=1) : mul f f n % 2 = 0 := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [mul]
      cases n with
      | zero =>
        rw [mul, show (0 : Nat)+1 = 1 by rfl, show tl f 0 = f 1 from rfl, Int.mul_comm (f 1) (f 0)]
        omega
      | succ n =>
        rw [mul_right (tl f) f n, show tl f (n+1) = f (n+1+1) from rfl,
            Int.mul_comm (f (n+1+1)) (f 0)]
        have hw := ih n (by omega) (tl f) (by omega)
        omega

end PartitionFilter.LogD
