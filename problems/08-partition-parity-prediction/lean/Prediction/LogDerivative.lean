import Prediction.Cauchy
import Prediction.Lambert

namespace PartitionFilter.LogD
open Ordinary

theorem delta (j : Nat) (c : Int) (f : Series) (n : Nat) :
    mul (fun i => if i=j then c else 0) f n =
      if j ≤ n then c * f (n-j) else 0 := by
  induction n generalizing f with
  | zero => by_cases h : j=0 <;> simp [mul,h,Ne.symm]
  | succ n ih =>
    rw [mul_right,ih]
    unfold tl
    by_cases h : j ≤ n
    · simp [h,show j ≤ n+1 by omega, show n+1 ≠ j by omega,show n+1-j=n-j+1 by omega]
    · by_cases w : n+1=j
      · subst j; simp [h]
      · simp [w,h,show ¬ j ≤ n+1 by omega]

theorem deriv_strip (j : Nat) (hj : 0 < j) (f : Series) :
    strip j (deriv f) = add (deriv (strip j f)) (mul (term j) (strip j f)) := by
  rw [comm (term j),strip_mul,comm f (term j),← strip_mul j (term j) f]
  rw [term_strip _ hj]
  funext n
  unfold add deriv
  rw [delta]
  unfold strip
  split
  · rename_i hn
    dsimp only
    rw [Int.ofNat_sub hn, Int.sub_mul, Int.mul_sub]
    omega
  · simp

theorem euler_add (b : Nat) (f g : Series) :
    euler b (add f g) = add (euler b f) (euler b g) := by
  induction b generalizing f g with
  | zero => rfl
  | succ b ih =>
    have h : strip (b+1) (add f g) = add (strip (b+1) f) (strip (b+1) g) := by
      funext n
      simp only [strip,add]
      split <;> omega
    simp only [euler,h,ih]

theorem log_identity (b : Nat) (f : Series) :
    euler b (deriv f) = add (deriv (euler b f)) (mul (sums b) (euler b f)) := by
  induction b generalizing f with
  | zero =>
    have z (n : Nat) : mul (sums 0) f n = 0 := by
      induction n generalizing f with
      | zero => simp [mul,sums]
      | succ n ih => rw [mul_right,ih]; simp [sums]
    funext n
    simp only [euler,add,z,Int.add_zero]
  | succ b ih =>
    rw [euler,deriv_strip _ (by omega),euler_add,ih,comm (term _),← euler_mul,
        euler,show sums (b+1) = add (sums b) (term (b+1)) from rfl,plus]
    rw [comm _ (term _)]
    funext n
    unfold add
    omega

theorem clear (b : Nat) (f : Series) :
    mul (deriv f) (euler b f) =
      add (mul (deriv (euler b f)) f) (mul (mul f (euler b f)) (sums b)) := by
  rw [comm (deriv f),euler_mul,comm f (deriv f),← euler_mul,log_identity,plus]
  rw [assoc (sums b),comm (euler b f) f,comm (sums b)]

end PartitionFilter.LogD
