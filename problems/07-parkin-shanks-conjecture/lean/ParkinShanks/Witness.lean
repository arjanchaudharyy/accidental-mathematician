import ParkinShanks.Envelope

namespace ParkinShanks.Witness
open Ordinary
set_option maxRecDepth 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000

/-- Bit i represents the coefficient of q^i. -/
def mulEuler : Nat → Nat → Nat
  | 0, w => w
  | b+1, w => mulEuler b (w ^^^ (w <<< (b+1)))

def Encodes (L w : Nat) (f : Series) : Prop :=
  ∀ i < L, ((w.testBit i).toNat : Int) = f i % 2

private theorem factor (L w j : Nat) (pos : 0 < j) (f : Series) :
    Encodes L (w ^^^ (w <<< j)) (strip j f) ↔ Encodes L w f := by
  have localEq (i : Nat) (h : j ≤ i → ((w.testBit (i-j)).toNat : Int) = f (i-j) % 2) :
      (((w ^^^ (w <<< j)).testBit i).toNat : Int) = strip j f i % 2 ↔
      ((w.testBit i).toNat : Int) = f i % 2 := by
    rw [Nat.testBit_xor,Nat.testBit_shiftLeft]
    unfold strip
    by_cases hj : j ≤ i
    · specialize h hj
      rw [if_pos hj,decide_eq_true hj]
      cases h1 : w.testBit i <;> cases h2 : w.testBit (i-j) <;>
        simp [h2] at h ⊢ <;> omega
    · simp [hj,show ¬ i ≥ j from hj]
  constructor
  · intro p i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      exact (localEq i (fun h => ih _ (by omega) (by omega))).mp (p i hi)
  · intro p i hi
    exact (localEq i (fun _ => p _ (by omega))).mpr (p i hi)

theorem encoding (L b w : Nat) (f : Series) :
    Encodes L (mulEuler b w) (euler b f) ↔ Encodes L w f := by
  induction b generalizing w f with
  | zero => rfl
  | succ b ih => rw [mulEuler,euler,ih,factor _ _ _ (by omega)]

theorem inverse_bits (L w : Nat) (h : mulEuler L w % 2^L = 1) :
    ∀ i < L, (w.testBit i).toNat = p i % 2 := by
  have enc : Encodes L w P := by
    apply (encoding L L w P).mp
    intro i hi
    have a := congrArg (fun z : Nat => z.testBit i) h
    simp only [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] at a
    rw [a,show euler L P i = _ from partition_inverse L i (by omega)]
    cases i with
    | zero => decide
    | succ i =>
      have hz : (1 : Nat).testBit (i+1) = false := by
        rw [Nat.testBit_succ]; simp
      simp [hz]
  intro i hi
  have a := enc i hi
  unfold P at a
  omega

def table : Nat :=
  6572404069045811093271182210903624635475540477823472619793225179591236869641972838089853341495547

theorem inverse : mulEuler 322 table % 2^322 = 1 := by decide +kernel

def readPrefix : Nat → Nat × Nat
  | 0 => (0,0)
  | i+1 =>
    let prev := readPrefix i
    let u := prev.1 + (table.testBit i).toNat
    (u,prev.2 + (2*(u : Int) - (↑(i+1 : Nat) : Int)).natAbs^2)

theorem correct (i : Nat) (hi : i ≤ 322) :
    readPrefix i = (odds i,energy i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [readPrefix,ih (by omega),inverse_bits _ _ inverse i (by omega)]
    rfl

def Pass (C n : Nat) := energy (2*n) ≤ 4*energy n + C*n^2

theorem small :
    energy 149 = 15263 ∧ energy 298 = 151513 ∧
    energy 161 = 16637 ∧ energy 322 = 196273 := by
  have read (i : Nat) (h : i ≤ 322) : energy i = (readPrefix i).2 := by rw [correct i h]
  rw [read 149 (by decide),read 298 (by decide),read 161 (by decide),read 322 (by decide)]
  decide +kernel

theorem counterexamples : ¬ Pass 4 149 ∧ ¬ Pass 5 161 := by
  unfold Pass
  rw [show 2*149=298 by decide,show 2*161=322 by decide,
      small.1,small.2.1,small.2.2.1,small.2.2.2]
  decide

def scan (C : Nat) : Nat → Bool
  | 0 => true
  | n+1 => (decide ((readPrefix (2*n)).2 ≤ 4*(readPrefix n).2 + C*n^2)) && scan C n

private theorem earlier (C m : Nat) (h : m ≤ 161) (ok : scan C m = true) :
    ∀ n < m, Pass C n := by
  induction m with
  | zero => intro n hn; omega
  | succ m ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq,correct _ (by omega),correct _ (by omega)] at ok
    intro n hn
    by_cases he : n=m
    · subst n; exact ok.1
    · exact ih (by omega) ok.2 n (by omega)

theorem first :
    (∀ n < 149, Pass 4 n) ∧ (∀ n < 161, Pass 5 n) :=
  ⟨earlier _ _ (by decide) (by decide +kernel),earlier _ _ (by decide) (by decide +kernel)⟩

theorem no_uniform_small (C : Nat) (h : C ≤ 5) : ¬ ∀ n, Pass C n := by
  intro ok
  have a := ok 161
  apply counterexamples.2
  unfold Pass at *
  exact Nat.le_trans a (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

theorem omitted_failure (n C : Nat) (h : ¬ Pass C n) :
    ¬ (4*n^3+48*mass n ≤ 12*mass (2*n)+n+3*(C*n^2)) :=
  fun w => h ((quadratic_iff n C).mpr w)

/-- These two large inputs are supplied only by external computation. -/
theorem dyadic_if (a : energy (2^29) = 146659194211835076)
    (b : energy (2*2^29) = 2252889351051764336) :
    ¬ Pass 5 (2^29) ∧ ¬ Pass 4 (2^29) := by
  unfold Pass
  simp only [a,b]
  decide +kernel

/-- Any eventual bound can be enlarged to one with no starting threshold. -/
theorem remove_start (C J : Nat) (h : ∀ j ≥ J, Pass C (2^j)) :
    ∃ B, ∀ j : Nat, Pass B (2^j) := by
  refine ⟨C + energy (2*2^J), ?_⟩
  intro j
  by_cases hj : J ≤ j
  · exact Nat.le_trans (h j hj)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _)
  · have le := monotone (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ J by omega)))
    have pos : 1 ≤ (2^j)^2 := Nat.pow_pos (Nat.pow_pos (by decide))
    have d := Nat.mul_le_mul_left (C+energy (2*2^J)) pos
    rw [Nat.mul_one] at d
    unfold Pass
    omega

theorem growth_ceiling (C : Nat) (h : ∀ j : Nat, Pass C (2^j)) (j : Nat) :
    4 * energy (2^j) ≤ (4 + j*C) * (2^j)^2 := by
  induction j with
  | zero => simp only [Nat.zero_mul,Nat.add_zero,Nat.pow_zero]; decide +kernel
  | succ j ih =>
    have d := h j
    unfold Pass at d
    rw [Nat.pow_succ,Nat.mul_comm (2^j) 2,Nat.mul_pow,Nat.add_mul j 1,
        Nat.one_mul,← Nat.add_assoc,Nat.mul_comm (2^2),← Nat.mul_assoc,Nat.add_mul (4+j*C) C]
    omega

end ParkinShanks.Witness
