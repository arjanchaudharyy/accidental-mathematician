import Std

namespace ParityEight

/-- Residue condition written without truncated subtraction. -/
def Target (d s r : Nat) : Prop :=
  (d*s+1)%192 = (24*r+32*d)%192

theorem lift (s r : Nat) (hs : s%24=19)  :
    ∃ D < 192, D%24=13 ∧ ∀ d t, d%192=D → t%192=s%192 → Target d t r := by
  have inv : ∃ v : Nat, ((s%192+160)*v)%192=1 := by
    have a : s%192=19 ∨ s%192=43 ∨ s%192=67 ∨ s%192=91 ∨ s%192=115 ∨ s%192=139 ∨ s%192=163 ∨ s%192=187 := by omega
    rcases a with a|a|a|a|a|a|a|a <;> rw [a]
    · exact ⟨59,by decide⟩
    · exact ⟨35,by decide⟩
    · exact ⟨11,by decide⟩
    · exact ⟨179,by decide⟩
    · exact ⟨155,by decide⟩
    · exact ⟨131,by decide⟩
    · exact ⟨107,by decide⟩
    · exact ⟨83,by decide⟩
  obtain ⟨v,hv⟩ := inv
  let D := (v*(24*r+191))%192
  have key : ((s%192+160)*D)%192=(24*r+191)%192 := by
    unfold D
    rw [Nat.mul_mod_mod,← Nat.mul_assoc,Nat.mul_mod,hv,Nat.one_mul,Nat.mod_mod]
  rw [Nat.add_mul,Nat.mul_comm (s%192)] at key
  have z : D%24=13 := by
    have x : (D*(s%192))%24=(D%24*19)%24 := by
      rw [Nat.mul_mod, show s%192%24=19 by omega]
    omega
  suffices ∃ D < 192, D%24=13 ∧ (D*(s%192)+1)%192=(24*r+32*D)%192 by
    obtain ⟨D,lt,eq,w⟩ := this
    refine ⟨D,lt,eq,?_⟩
    intro d t hd ht
    unfold Target
    rw [Nat.add_mod, Nat.mul_mod d t, hd, ht, Nat.mod_add_mod, Nat.add_mod_mod,
        w, Nat.add_mod (24*r) (32*d), Nat.mul_mod 32 d,hd]
    rw [Nat.add_mod (24*r) (32*D),Nat.mul_mod 32 D,Nat.mod_eq_of_lt lt]
  exact ⟨D,Nat.mod_lt _ (by decide),z,by omega⟩

private theorem square (u : Nat) (hu : u%6=1 ∨ u%6=5) : u^2%6=1 := by
  rw [Nat.pow_two,Nat.mul_mod]
  rcases hu with h|h <;> rw [h] <;> decide

theorem localize {d s r u n : Nat} (hd : d%24=13) (hs : s%24=19)
    (hr : r<8) (h : Target d s r) (hu : u%6=1 ∨ u%6=5)
    (eq : 24*n+32*d*u^2=d*s+1 ∨ 24*n+32*s*u^2=d*s+1) :
    n%8=r := by
  have aux (a : Nat) : (32*a*u^2)%192=(32*a)%192 := by
    have t := square u hu
    have f : u^2 = 1+6*(u^2/6) := by omega
    rw [f,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc, Nat.mul_right_comm 32 a 6,
        Nat.mul_assoc (32*6),Nat.add_comm,Nat.mul_add_mod]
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
end ParityEight

#print axioms ParityEight.lift
#print axioms ParityEight.localize
#print axioms ParityEight.both
