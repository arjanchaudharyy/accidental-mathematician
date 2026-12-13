import ParkinShanks.Frobenius
namespace PartitionFilter.LogD
open Ordinary

def tl (f : Series) : Series := fun n => f (n+1)
def mul (f g : Series) : Nat → Int
  | 0 => f 0 * g 0
  | n+1 => f 0 * g (n+1) + mul (tl f) g n

def deriv (f : Series) : Series := fun i => (i : Int) * f i
def add (f g : Series) : Series := fun i => f i + g i

theorem mul_right (f g : Series) (n : Nat) :
    mul f g (n+1) = f (n+1)*g 0 + mul f (tl g) n := by
  induction n generalizing f with
  | zero => simp only [mul,tl]; omega
  | succ n ih =>
    rw [mul, ih (tl f),mul.eq_2]
    simp only [tl]
    omega

theorem comm (f g : Series) : mul f g = mul g f := by
  funext n
  induction n generalizing f g with
  | zero => simp [mul,Int.mul_comm]
  | succ n ih => rw [mul,mul_right g f,ih,Int.mul_comm (f 0)]

theorem plus (f g h : Series) : mul (add f g) h = add (mul f h) (mul g h) := by
  funext n
  induction n generalizing f g with
  | zero => simp [mul,add,Int.add_mul]
  | succ n ih =>
    rw [mul,show tl (add f g) = add (tl f) (tl g) from rfl,ih]
    simp only [add,mul,Int.add_mul]
    omega

theorem scalar (c : Int) (f g : Series) :
    mul (fun i => c*f i) g = fun i => c * mul f g i := by
  funext n
  induction n generalizing f with
  | zero => simp [mul,Int.mul_assoc]
  | succ n ih =>
    rw [mul,show tl (fun i => c*f i) = (fun i => c*tl f i) from rfl, ih, mul.eq_2]
    rw [Int.mul_add,Int.mul_assoc]

theorem assoc (f g h : Series) : mul (mul f g) h = mul f (mul g h) := by
  funext n
  induction n generalizing f with
  | zero => simp [mul,Int.mul_assoc]
  | succ n ih =>
    have e : tl (mul f g) = add (fun i => f 0 * tl g i) (mul (tl f) g) := by
      funext i
      rfl
    rw [mul,e,plus,scalar]
    unfold add
    rw [ih,mul.eq_2,mul.eq_2,mul.eq_1,Int.mul_add,Int.mul_assoc,Int.add_assoc]

theorem strip_mul (j : Nat) (f g : Series) :
    mul (strip j f) g = strip j (mul f g) := by
  funext n
  induction n generalizing g with
  | zero =>
    simp only [mul,strip]; split <;> simp_all [mul]
  | succ n ih =>
    rw [mul_right,ih]
    unfold strip
    by_cases hj : j ≤ n
    · rw [if_pos hj, if_pos (by omega : j ≤ n+1), if_pos (by omega : j ≤ n+1),
          show n+1-j=n-j+1 by omega,mul_right f g (n-j)]
      rw [Int.sub_mul,mul_right f g n]; omega
    · by_cases he : j=n+1
      · subst j
        simp [mul_right, mul.eq_1,strip,Int.sub_mul]
        <;> omega
      · simp [hj,show ¬j ≤ n+1 by omega,mul_right]

theorem euler_mul (b : Nat) (f g : Series) : mul (euler b f) g = euler b (mul f g) := by
  induction b generalizing f with
  | zero => rfl
  | succ b ih => rw [euler,ih,strip_mul,euler]

end PartitionFilter.LogD
