import ParkinShanks.Frobenius
import Cutoff.Bridge

namespace Ordinary.Five

def copies (j : Nat) : Nat → Series → Series
  | 0, f => f
  | r+1, f => strip j (copies j r f)

private theorem fresh (j : Nat) (f : Series) (n : Nat) :
    copies j 5 f n % 5 = strip (5*j) f n % 5 := by
  simp only [copies, strip, Nat.sub_sub]
  by_cases h : j ≤ n
  · rw [if_pos h]
    by_cases h2 : j ≤ n-j
    · simp only [if_pos h2]
      by_cases h3 : j ≤ n-(j+j)
      · simp only [if_pos h3]
        by_cases h4 : j ≤ n-(j+j+j)
        · simp only [if_pos h4]
          rw [show j+j+j+j+j = 5*j by omega]
          split <;> split <;> omega
        · simp only [if_neg h4, if_neg (show ¬5*j ≤ n by omega)]
          omega
      · simp only [if_neg h3, if_neg (show ¬5*j ≤ n by omega)]
        omega
    · simp only [if_neg h2, if_neg (show ¬5*j ≤ n by omega)]
      omega
  · simp only [if_neg h, Int.sub_zero, if_neg (show ¬5*j ≤ n by omega)]

private theorem congrCopies (j r : Nat) {f g : Series}
    (h : ∀ i, f i % 5 = g i % 5) (n : Nat) :
    copies j r f n % 5 = copies j r g n % 5 := by
  induction r generalizing n with
  | zero => exact h n
  | succ r ih =>
    rw [copies,copies]
    have := ih n
    have := ih (n-j)
    unfold strip
    split <;> omega

private theorem twenty (j : Nat) (f : Series) (n : Nat) :
    copies j 19 (strip j f) n % 5 = copies (5*j) 4 f n % 5 := by
  change copies j 5 (copies j 5 (copies j 5 (copies j 5 f))) n % 5 = _
  refine (fresh _ _ _).trans (congrCopies (5*j) 1 ?_ n)
  intro i
  refine (fresh _ _ _).trans (congrCopies (5*j) 1 ?_ i)
  intro k
  refine (fresh _ _ _).trans (congrCopies (5*j) 1 ?_ k)
  exact fresh j f

private theorem block (b r : Nat) (hr : r ≤ 19) :
    productCoeff (19*b+r) = copies (b+1) r (productCoeff (19*b)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext n
    rw [Nat.add_succ,productCoeff,copies]
    simp only [show (19*b+r)/19=b by omega,ih (by omega),strip]

def filter5 : Nat → Series → Series
  | 0, f => f
  | b+1, f => copies (5*(b+1)) 4 (filter5 b f)

private theorem move (j b : Nat) (f : Series) :
    filter5 b (strip j f) = strip j (filter5 b f) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [filter5,filter5,ih]
    simp only [copies,shift_mul _ j]

private theorem reduce (b : Nat) (f : Series) (n : Nat)
    (h : ∀ i ≤ n, euler b f i = if i=0 then 1 else 0) :
    productCoeff (19*b) n % 5 = filter5 b f n % 5 := by
  induction b generalizing f n with
  | zero =>
    change (if n=0 then (1 : Int) else 0) % 5 = f n % 5
    rw [show f n = _ from h n (Nat.le_refl _)]
  | succ b ih =>
    rw [Nat.mul_succ,block _ 19 (by decide), filter5]
    have aux (r i : Nat) (hi : i ≤ n) :
        copies (b+1) r (productCoeff (19*b)) i % 5 =
        copies (b+1) r (filter5 b (strip (b+1) f)) i % 5 := by
      induction r generalizing i with
      | zero => exact ih _ i (fun k hk => h k (by omega))
      | succ r ir =>
        rw [copies,copies]
        have h1 := ir i hi
        have h2 := ir (i-(b+1)) (by omega)
        unfold strip at h1 h2 ⊢
        split <;> omega
    rw [aux 19 n (by omega),move,twenty]

theorem eta19 (n : Nat) :
    A (24*n+19) = (filter5 n P n % 5).toNat := by
  unfold A
  simp only [show (24*n+19)%24=19 by omega, ↓reduceIte,show (24*n+19)/24=n by omega]
  rw [reduce n P n (fun i hi => partition_inverse n i hi)]

def FilteredSection : Prop :=
  ∀ a n : Nat, a%2 = 1 →
    p (5^a*n + (19*5^a+1)/24) % 5^(a+1) =
      (5^a*(3^(a-1)*(filter5 n P n % 5).toNat)) % 5^(a+1)

theorem odd_iff : OddSection ↔ FilteredSection := by
  unfold OddSection FilteredSection
  simp only [eta19]

/-- Multiply by E(q)^6 truncated to b factors per copy. -/
def den : Nat → Series → Series
  | 0, f => f
  | b+1, f => copies (b+1) 6 (den b f)

/-- Coefficients of E(q^5)^5 with b factors per copy. -/
def num : Nat → Series
  | 0 => fun n => if n=0 then 1 else 0
  | b+1 => copies (5*(b+1)) 5 (num b)

private theorem commuteDen (j b : Nat) (f : Series) :
    den b (strip j f) = strip j (den b f) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [den,den,ih]
    simp only [copies,shift_mul _ j]

private theorem commuteBlock (j r b : Nat) (f : Series) :
    den b (copies j r f) = copies j r (den b f) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [copies,copies,commuteDen,ih]

private theorem rotate (j r : Nat) (g : Series) :
    strip j (copies j r g) = copies j r (strip j g) := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg (strip j) ih

private theorem six (j : Nat) (g : Series) :
    copies j 6 (copies j 19 g) = copies j 5 (copies j 19 (strip j g)) := by
  exact (rotate j 5 (copies j 19 g)).trans (congrArg (copies j 5) (rotate j 19 g))

theorem cleared (b n : Nat) :
    den b (productCoeff (19*b)) n % 5 = num b n % 5 := by
  induction b generalizing n with
  | zero => rfl
  | succ b ih =>
    simp only [Nat.mul_succ 19 b,block _ 19 (by decide),den,num,commuteBlock,six]
    conv => lhs; rw [fresh]
    let f := den b (productCoeff (19*b))
    refine congrCopies (5*(b+1)) 1 (f := copies (b+1) 19 (strip (b+1) f)) (g := copies (5*(b+1)) 4 (num b)) ?_ n
    intro i
    exact (twenty _ f i).trans (congrCopies _ 4 ih i)

private theorem scale (b n : Nat) (c : Int) (f : Series) :
    den b (fun i => c*f i) n = c * den b f n := by
  induction b generalizing n with
  | zero => rfl
  | succ b ih =>
    rw [den,den]
    have t (r i : Nat) :
        copies (b+1) r (den b (fun i => c*f i)) i = c * copies (b+1) r (den b f) i := by
      induction r generalizing i with
      | zero => exact ih i
      | succ r ir =>
        rw [copies,copies]
        unfold strip
        rw [ir,ir,Int.mul_sub]
        split <;> simp
    exact t _ _

private theorem diag (b n : Nat) (m : Int) (f g : Series)
    (h : ∀ k < n, f k % m = g k % m) :
    ∀ i ≤ n, (den b f i - den b g i)%m = (f i - g i)%m := by
  induction b with
  | zero => intro i _; rfl
  | succ b ih =>
    intro k hk
    rw [den,den]
    suffices ∀ r i, i ≤ n →
        (copies (b+1) r (den b f) i - copies (b+1) r (den b g) i)%m = (f i-g i)%m from this 6 k hk
    intro r
    induction r with
    | zero => exact ih
    | succ r ir =>
      intro i hi
      rw [copies,copies]
      unfold strip
      split
      · rename_i he
        have swap (x y z w : Int) : x-y-(z-w)=x-z-(y-w) := by omega
        rw [swap,Int.sub_emod,ir i hi,ir _ (by omega)]
        rw [Int.sub_emod (f (i-(b+1))),h _ (by omega)]
        simp
      · simpa using ir i hi

def sec5 (a : Nat) : Series :=
  fun n => p (5^a*n + (19*5^a+1)/24)

def scalar (a : Nat) : Int := 5^a * 3^(a-1)

/-- Denominator-cleared odd case of the 5-adic partition dissection. -/
def Dissection : Prop :=
  ∀ a b n : Nat, a%2 = 1 → n ≤ b →
    den b (sec5 a) n % (5^(a+1)) = (scalar a * num b n) % (5^(a+1))

private theorem liftMod (a : Nat) {x y : Int} (h : x%5=y%5) :
    (scalar a * x) % (5^(a+1)) = (scalar a * y) % (5^(a+1)) := by
  have hp : (0 : Int) < 5^a := Int.pow_pos (by decide)
  rw [scalar,Int.mul_assoc,Int.mul_assoc,Int.pow_succ,Int.mul_emod_mul_of_pos _ _ hp,
      Int.mul_emod_mul_of_pos _ _ hp,Int.mul_emod _ x,Int.mul_emod _ y,h]

theorem extract (h : Dissection) (a b n : Nat) (ha : a%2=1) (hn : n ≤ b) :
    sec5 a n % (5^(a+1)) = (scalar a * productCoeff (19*b) n) % (5^(a+1)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have d := diag b n (5^(a+1)) (sec5 a) (fun i => scalar a * productCoeff (19*b) i)
      (fun k hk => ih k hk (by omega)) n (Nat.le_refl _)
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    rw [← d,scale]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
      ((h a b n ha hn).trans (liftMod a (cleared b n).symm))

theorem odd_of_dissection (h : Dissection) : OddSection := by
  intro a n ha
  have eq := extract h a n n ha (Nat.le_refl _)
  have t : (A (24*n+19) : Int) = productCoeff (19*n) n % 5 := by
    unfold A
    simp only [show (24*n+19)%24=19 by omega, ↓reduceIte,show (24*n+19)/24=n by omega]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have r := eq.trans (liftMod a (x := productCoeff (19*n) n) (y := A (24*n+19))
    (by rw [t,Int.emod_emod]))
  apply Int.ofNat_inj.mp
  simp only [Int.ofNat_emod,Int.natCast_mul,Int.natCast_pow]
  unfold scalar sec5 at r
  rw [Int.mul_assoc] at r
  exact r

theorem no_cutoff_of_dissection (h : Dissection) (e : EtaHecke) (s : SectionSpace) :
    ¬ ∃ K, Universal.Cutoff p K :=
  no_cutoff (odd_of_dissection h) e s

end Ordinary.Five
