import Std

namespace ParityFour

/-- Residue condition written without truncated subtraction. -/
def Target (d s r : Nat) : Prop :=
  (d*s+1)%96 = (24*r+16*d)%96

theorem lift (s r : Nat) (hs : s%24=11) (hr : r<4) :
    ∃ D < 96, D%24=5 ∧ ∀ d t, d%96=D → t%96=s%96 → Target d t r := by
  have a : s%96=11 ∨ s%96=35 ∨ s%96=59 ∨ s%96=83 := by omega
  have b : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
  suffices ∃ D < 96, D%24=5 ∧ (D*(s%96)+1)%96=(24*r+16*D)%96 by
    obtain ⟨D,lt,eq,w⟩ := this
    refine ⟨D,lt,eq,?_⟩
    intro d t hd ht
    unfold Target
    rw [Nat.add_mod, Nat.mul_mod d t, hd, ht, Nat.mod_add_mod, Nat.add_mod_mod,
        w, Nat.add_mod (24*r) (16*d), Nat.mul_mod 16 d,hd]
    rw [Nat.add_mod (24*r) (16*D),Nat.mul_mod 16 D,Nat.mod_eq_of_lt lt]
  rcases a with a|a|a|a <;> rw [a] <;> rcases b with b|b|b|b <;> subst r <;>
    first | exact ⟨5,by decide,by decide,by decide⟩
          | exact ⟨29,by decide,by decide,by decide⟩
          | exact ⟨53,by decide,by decide,by decide⟩
          | exact ⟨77,by decide,by decide,by decide⟩

private theorem square (u : Nat) (hu : u%6=1 ∨ u%6=5) : u^2%6=1 := by
  rw [Nat.pow_two,Nat.mul_mod]
  rcases hu with h|h <;> rw [h] <;> decide

theorem localize {d s r u n : Nat} (hd : d%24=5) (hs : s%24=11)
    (hr : r<4) (h : Target d s r) (hu : u%6=1 ∨ u%6=5)
    (eq : 24*n+16*d*u^2=d*s+1 ∨ 24*n+16*s*u^2=d*s+1) :
    n%4=r := by
  have aux (a : Nat) : (16*a*u^2)%96=(16*a)%96 := by
    have t := square u hu
    have f : u^2 = 1+6*(u^2/6) := by omega
    rw [f,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc, Nat.mul_right_comm 16 a 6,
        Nat.mul_assoc (16*6),Nat.add_comm,Nat.mul_add_mod]
  unfold Target at h
  rcases eq with e|e
  · rw [← e,Nat.add_mod,aux] at h
    omega
  · rw [← e,Nat.add_mod,aux] at h
    omega

theorem both (xs : List Nat) (even : xs.length%2=0) (odd : xs.sum%2=1) :
    ∀ r : Nat, r < 2 → ∃ x ∈ xs, x%2=r := by
  intro r hr
  apply Classical.byContradiction
  intro no
  have all : ∀ x ∈ xs, x%2=1-r := by
    intro x hx
    have h : x%2 ≠ r := fun he => no ⟨x,hx,he⟩
    omega
  have aux (l : List Nat) (a : ∀ x ∈ l, x%2=1-r) :
      l.sum%2=(l.length*(1-r))%2 := by
    induction l with
    | nil => simp
    | cons x ys ih =>
      rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_mod,a x (by simp),
          ih (fun z hz => a z (by simp [hz])),Nat.add_comm (1-r),
          Nat.mod_add_mod]
  have eq := aux xs all
  rw [Nat.mul_mod,even] at eq
  omega
end ParityFour

#print axioms ParityFour.lift
#print axioms ParityFour.localize
#print axioms ParityFour.both
