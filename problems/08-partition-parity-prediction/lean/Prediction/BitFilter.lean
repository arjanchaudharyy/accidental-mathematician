import ParkinShanks.Frobenius

/- Reverse the coefficient order so multiplication never increases the width. -/
namespace PartitionFilter
open Ordinary

def bit (L w i : Nat) : Bool := w.testBit (L-1-i)

def Represents (L w : Nat) (f : Series) : Prop :=
  ∀ i < L, ((bit L w i).toNat : Int) = f i % 2

def sweep : Nat → Nat → Nat
  | 0, w => w
  | b+1, w => sweep b (w ^^^ (w >>> (b+1)))

theorem width {L w : Nat} (h : w < 2^L) (j : Nat) :
    w ^^^ (w >>> j) < 2^L :=
  Nat.xor_lt_two_pow h (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) h)

theorem window (L w j i : Nat) (hw : w < 2^L) (hi : i < L) :
    bit L (w >>> j) i = if j ≤ i then bit L w (i-j) else false := by
  unfold bit
  rw [Nat.testBit_shiftRight]
  split
  · rw [show j+(L-1-i)=L-1-(i-j) by omega]
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw
      (Nat.pow_le_pow_right (by decide) (by omega)))

theorem factor (L w j : Nat) (hw : w < 2^L) (pos : 0 < j) (f : Series) :
    Represents L (w ^^^ (w >>> j)) (strip j f) ↔ Represents L w f := by
  have eq (i : Nat) (hi : i < L) (h : j ≤ i →
      ((bit L w (i-j)).toNat : Int) = f (i-j) % 2) :
      ((bit L (w ^^^ (w >>> j)) i).toNat : Int) = strip j f i % 2 ↔
      ((bit L w i).toNat : Int) = f i % 2 := by
    have ex : bit L (w ^^^ (w >>> j)) i = (bit L w i ^^ bit L (w >>> j) i) :=
      Nat.testBit_xor _ _ _
    rw [ex,window _ _ _ _ hw hi]
    unfold strip
    split
    · rename_i hj
      specialize h hj
      cases e : bit L w i <;> cases d : bit L w (i-j) <;>
        simp [d] at h ⊢ <;> omega
    · simp
  constructor
  · intro h i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      exact (eq i hi (fun _ => ih _ (by omega) (by omega))).mp (h _ hi)
  · intro h i hi
    exact (eq i hi (fun _ => h _ (by omega))).mpr (h _ hi)

theorem encoding (L b w : Nat) (hw : w < 2^L) (f : Series) :
    Represents L (sweep b w) (euler b f) ↔ Represents L w f := by
  induction b generalizing w f with
  | zero => rfl
  | succ b ih =>
    rw [sweep,euler,ih _ (width hw _),factor _ _ _ hw (by omega)]

def Certified (L w : Nat) := w < 2^L ∧ sweep L w = 2^(L-1)

theorem certified {L w : Nat} (h : Certified L w) :
    Represents L w P := by
  apply (encoding L L w h.1 P).mp
  intro i hi
  rw [h.2,show euler L P i = _ from partition_inverse L i (by omega)]
  unfold bit
  rw [Nat.testBit_two_pow]
  by_cases he : i=0
  · subst i; simp
  · simp [he,show L-1 ≠ L-1-i by omega]

theorem lookup {L w : Nat} (h : Certified L w) (i : Nat) (hi : i < L) :
    (bit L w i).toNat = p i % 2 := by
  have := certified h i hi
  unfold P at this
  omega

def taps (w : Nat) : List Nat → Nat
  | [] => 0
  | j::js => (w >>> j) ^^^ taps w js

def delayed (i : Nat) : List Nat → Nat
  | [] => 0
  | j::js => (if j ≤ i then p (i-j) else 0) + delayed i js

theorem filtered {L w : Nat} (h : Certified L w) (i : Nat) (hi : i < L)
    (js : List Nat) :
    (bit L (taps w js) i).toNat = delayed i js % 2 := by
  induction js with
  | nil => simp [bit,taps,delayed]
  | cons j js ih =>
    have e : bit L (taps w (j::js)) i =
        (bit L (w >>> j) i ^^ bit L (taps w js) i) := Nat.testBit_xor _ _ _
    rw [e,window _ _ _ _ h.1 hi,delayed]
    split
    · have z := lookup h (i-j) (by omega)
      cases a : bit L w (i-j) <;> cases b : bit L (taps w js) i <;>
        simp [a,b] at z ih ⊢ <;> omega
    · simp [ih]
end PartitionFilter
