import Research.FiniteReturn
import Research.Combine

namespace UniformReturn

private theorem cancel_add {x y z M : Nat} (h : (x+z)%M = (y+z)%M) : x%M = y%M := by
  by_cases h0 : M = 0
  · subst M; simp at *; exact h
  have aux (u : Nat) : ((u+z)%M+(M-z%M))%M = u%M := by
    rw [← Nat.add_mod_mod u z M, Nat.mod_add_mod]
    rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt z (show 0 < M by omega))), Nat.add_mod_right]
  rw [← aux x, h, aux]

private theorem cancel_pow {M x y n : Nat} (hu : M%5 ≠ 0)
    (h : (5^n*x)%M = (5^n*y)%M) : x%M = y%M := by
  have oneWay (a b : Nat) (ab : b ≤ a) (e : (5^n*a)%M = (5^n*b)%M) : a%M = b%M := by
    have div : M ∣ 5^n*(a-b) := by
      rw [Nat.mul_sub]
      have s := Nat.mod_add_div (5^n*a) M
      have t := Nat.mod_add_div (5^n*b) M
      rw [← s, ← t, e, Nat.add_sub_add_left, ← Nat.mul_sub]
      exact Nat.dvd_mul_right _ _
    have both := DelayProof.combine hu div (Nat.dvd_mul_right (5^n) (a-b))
    obtain ⟨k,hk⟩ := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0 < 5)) both
    rw [show a = M*k+b by omega, Nat.mul_add_mod]
  rcases Nat.le_total y x with l|l
  · exact oneWay x y l h
  · exact (oneWay y x l h.symm).symm

/-- A finite family of series modulo M closed under T(25) on indices divisible
    by five. The last term has multiplier 5^weight. No period is assumed. -/
structure Space (M : Nat) where
  size : Nat
  coeff : Fin size → Nat → Fin M
  root : Fin size
  T : Fin size → Fin size
  weight : Nat
  stable : ∀ i n, 0 < n →
    (coeff (T i) (5*n)).val =
      ((coeff i (125*n)).val + 5^weight *
        (if n%5 = 0 then (coeff i (n/5)).val else 0))%M

namespace Space
variable {M : Nat} (S : Space M)

abbrev UnitIndex := {x : Nat // x%5 ≠ 0}
def zero (pos : 0 < M) : Fin M := ⟨0,pos⟩

def row (pos : 0 < M) (x : UnitIndex) (n : Nat) (i : Fin S.size) : Fin M :=
  if n = 0 then zero pos else S.coeff i (5^(2*n-1)*x.val)

theorem rule (pos : 0 < M) (x : UnitIndex) (n : Nat) (i : Fin S.size) :
    (S.row pos x (n+1) (S.T i)).val =
    ((S.row pos x (n+2) i).val + 5^S.weight * (S.row pos x n i).val)%M := by
  have xp : 0 < x.val := by have := x.property; omega
  cases n with
  | zero =>
    have h := S.stable i x.val xp
    rw [if_neg x.property] at h
    exact h
  | succ n =>
    let y := 5^(2*n+1)*x.val
    have hp : 0 < y := Nat.mul_pos (Nat.pow_pos (by decide)) xp
    have h := S.stable i (5*y) (by omega)
    rw [if_pos (Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right 5 y)), Nat.mul_div_cancel_left _ (by decide)] at h
    have e (j : Nat) : S.row pos x (j+1) i = S.coeff i (5^(2*j+1)*x.val) := by
      simp [row,show 2*(j+1)-1=2*j+1 by omega]
    rw [e (n+1+1),e n]
    have sh : S.row pos x (n+1+1) (S.T i) = S.coeff (S.T i) (5*(5*y)) := by
      simp only [row, Nat.succ_ne_zero, ↓reduceIte]
      rw [show 2*(n+1+1)-1 = 2+(2*n+1) by omega,Nat.pow_add,Nat.mul_assoc]
      change S.coeff _ (5^2*y) = _
      rw [← Nat.mul_assoc 5 5]
    rw [sh, show 2*(n+1+1)+1 = 4+(2*n+1) by omega,Nat.pow_add,Nat.mul_assoc]
    rw [← Nat.mul_assoc 125 5] at h
    exact h

/-- The exponent is chosen once for every index prime to 5. -/
theorem oddExponent (hu : M%5 ≠ 0) :
    ∃ a : Nat, a%2 = 1 ∧ ∀ x : Nat, x%5 ≠ 0 → (S.coeff S.root (5^a*x)).val = 0 := by
  have pos : 0 < M := by omega
  let V := Fin S.size → Fin M
  let z : V := fun _ => zero pos
  have vl : Listed V := maps (fin S.size) (fin M) (zero pos)
  let s : UnitIndex → Nat → V × V := fun x n => (S.row pos x n, S.row pos x (n+1))
  have fw (x y : UnitIndex) (n : Nat) (h : s x n = s y n) :
      s x (n+1) = s y (n+1) := by
    obtain ⟨e,g⟩ := Prod.mk.inj h
    refine Prod.ext g ?_
    change S.row pos x (n+2) = S.row pos y (n+2)
    funext i
    have r := S.rule pos x n i
    rw [e,g,S.rule] at r
    have v := cancel_add r
    rw [Nat.mod_eq_of_lt (Fin.isLt _), Nat.mod_eq_of_lt (Fin.isLt _)] at v
    exact Fin.ext v.symm
  have bw (x : UnitIndex) (i j : Nat) (h : s x (i+1) = s x (j+1)) :
      s x i = s x j := by
    obtain ⟨e,g⟩ := Prod.mk.inj h
    refine Prod.ext ?_ e
    change S.row pos x i = S.row pos x j
    funext k
    have r := S.rule pos x i k
    rw [e,g,S.rule] at r
    rw [Nat.add_comm, Nat.add_comm (S.row pos x (j+2) k).val] at r
    have v := cancel_pow hu (cancel_add r)
    rw [Nat.mod_eq_of_lt (Fin.isLt _), Nat.mod_eq_of_lt (Fin.isLt _)] at v
    exact Fin.ext v.symm
  obtain ⟨t,ret⟩ := simultaneous (prod vl vl) (z,z) s fw bw
  refine ⟨2*(t+1)-1,by omega,?_⟩
  intro x hx
  have v := congrFun (Prod.mk.inj (ret ⟨x,hx⟩)).1 S.root
  exact congrArg Fin.val v

end Space
end UniformReturn
