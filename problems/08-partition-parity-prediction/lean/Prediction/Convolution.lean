import Prediction.BitFilter

/- Mod-two coefficient identities, using finite Euler products of arbitrary
   depth and actual ordinary partition counts. -/
namespace PartitionFilter.Conv
open Ordinary

/-- Multiplication by ∏_{1 ≤ j ≤ b} (1-q^(a*j)). -/
def scaled (a : Nat) : Nat → Series → Series
  | 0, f => f
  | b+1, f => scaled a b (strip (a*(b+1)) f)

/-- Multiplication by E_b(q)^m. -/
def power (b : Nat) : Nat → Series → Series
  | 0, f => f
  | m+1, f => power b m (euler b f)

/-- Convolution with the polynomial having one monomial per listed delay. -/
def mask : List Nat → Series → Series
  | [], _ => fun _ => 0
  | j::js, f => fun i => (if j ≤ i then f (i-j) else 0) + mask js f i

def unitSeries : Series := fun i => if i=0 then 1 else 0

theorem mask_partition (js : List Nat) :
    mask js P = fun i => (delayed i js : Int) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    funext i
    simp only [mask,ih,delayed,Int.natCast_add,P]
    split <;> rfl

private theorem move (a b j : Nat) (f : Series) :
    strip j (scaled a b f) = scaled a b (strip j f) := by
  induction b generalizing f with
  | zero => rfl
  | succ b ih => rw [scaled,scaled,ih,shift_mul]

private theorem respect (a b : Nat) (f g : Series)
    (h : ∀ i, f i % 2 = g i % 2) :
    ∀ i, scaled a b f i % 2 = scaled a b g i % 2 := by
  induction b generalizing f g with
  | zero => exact h
  | succ b ih =>
    rw [scaled,scaled]
    apply ih
    intro i
    have h1 := h i
    have h2 := h (i-a*(b+1))
    unfold strip
    split <;> omega

private theorem twice (j : Nat) (f : Series) (i : Nat) :
    strip j (strip j f) i % 2 = strip (2*j) f i % 2 := by
  unfold strip
  rw [Nat.sub_sub,Nat.two_mul]
  repeat' first | omega | split

theorem square (a b : Nat) (f : Series) (i : Nat) :
    scaled a b (scaled a b f) i % 2 = scaled (2*a) b f i % 2 := by
  induction b generalizing f with
  | zero => rfl
  | succ b ih =>
    rw [scaled,scaled,scaled,move,Nat.mul_assoc 2 a]
    exact (respect a b _ _ (respect a b _ _ (twice _ f)) i).trans (ih _)

private theorem one (b : Nat) (f : Series) : scaled 1 b f = euler b f := by
  induction b generalizing f with
  | zero => rfl
  | succ b ih => rw [scaled,euler,Nat.one_mul,ih]

private theorem add (b m n : Nat) (f : Series) :
    power b (m+n) f = power b m (power b n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,power,power,ih]

theorem frobenius (k b : Nat) (f : Series) (i : Nat) :
    power b (2^k) f i % 2 = scaled (2^k) b f i % 2 := by
  induction k generalizing f i with
  | zero => rw [Nat.pow_zero,one]; rfl
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2]
    conv => lhs; rw [Nat.two_mul,add,ih]
    exact (respect _ _ _ _ (ih f) i).trans (square _ _ _ _)

private theorem move_mask (js : List Nat) (j : Nat) (f : Series) :
    strip j (mask js f) = mask js (strip j f) := by
  induction js with
  | nil => funext i; simp [strip,mask]
  | cons h js ih =>
    funext i
    have eq := congrFun ih i
    unfold strip at eq ⊢
    simp only [mask,Nat.sub_sub,Nat.add_comm j h]
    repeat' first | omega | split

theorem mask_euler (js : List Nat) (b : Nat) (f : Series) :
    euler b (mask js f) = mask js (euler b f) := by
  induction b generalizing f with
  | zero => rfl
  | succ b ih => rw [euler,euler,move_mask,ih]

theorem mask_power (js : List Nat) (b m : Nat) (f : Series) :
    power b m (mask js f) = mask js (power b m f) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => rw [power,power,mask_euler,ih]

private theorem local_power (b m n : Nat) (f g : Series)
    (h : ∀ i ≤ n, f i = g i) :
    power b m f n = power b m g n := by
  induction m generalizing f g with
  | zero => exact h n (Nat.le_refl _)
  | succ m ih =>
    rw [power,power]
    exact ih _ _ (fun i hi => local_euler b i (fun j hj => h j (by omega)))

/-- U(q) E_b(q^(2^k)) = B(q) E_b(q)^(2^k−1) at every degree n ≤ b
    over F₂. The left input is the sum of actual delayed partition numbers. -/
theorem convolution (js : List Nat) (k b n : Nat) (hn : n ≤ b) :
    scaled (2^k) b (fun i => (delayed i js : Int)) n % 2 =
      mask js (power b (2^k-1) unitSeries) n % 2 := by
  rw [← mask_partition,← frobenius,← mask_power]
  have t : power b (2^k) (mask js P) =
      power b (2^k-1) (euler b (mask js P)) := by
    have p := Nat.two_pow_pos k
    conv => lhs; rw [show 2^k=2^k-1+1 by omega,power]
  rw [t,mask_euler]
  apply congrArg (fun x : Int => x % 2)
  apply local_power
  intro i hi
  clear t
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [mask,ih]
    have q : euler b P (i-j) = unitSeries (i-j) := partition_inverse _ _ (by omega)
    rw [q]

/-- A truncated convolution, summing over the first t coefficients of f. -/
def mix (f : Series) : Nat → Series → Series
  | 0, _ => fun _ => 0
  | t+1, g => fun i => mix f t g i + if t ≤ i then f t * g (i-t) else 0

private theorem move_mix (f : Series) (t j : Nat) (g : Series) :
    strip j (mix f t g) = mix f t (strip j g) := by
  induction t with
  | zero => funext i; simp [strip,mix]
  | succ t ih =>
    funext i
    have eq := congrFun ih i
    unfold strip at eq ⊢
    simp only [mix,Nat.sub_sub,Nat.add_comm j t,Int.mul_sub]
    repeat' first | omega | (simp only [Int.mul_zero] at *; omega) | split

private theorem move_scaled (f : Series) (t a b : Nat) (g : Series) :
    scaled a b (mix f t g) = mix f t (scaled a b g) := by
  induction b generalizing g with
  | zero => rfl
  | succ b ih => rw [scaled,scaled,move_mix,ih]

private theorem mix_unit (f : Series) (t i : Nat) :
    mix f t unitSeries i = if i < t then f i else 0 := by
  induction t with
  | zero => simp [mix]
  | succ t ih =>
    simp only [mix,ih]
    unfold unitSeries
    by_cases h : i=t
    · subst t; simp
    repeat' first | omega | (simp only [Int.mul_zero]; omega) | split

private theorem local_scaled (a b n : Nat) (f g : Series)
    (h : ∀ i ≤ n, f i = g i) :
    scaled a b f n = scaled a b g n := by
  induction b generalizing f g with
  | zero => exact h _ (Nat.le_refl _)
  | succ b ih =>
    rw [scaled,scaled]
    apply ih
    intro i hi
    simp only [strip,h i hi,h (i-a*(b+1)) (by omega)]

theorem expansion (a b n : Nat) (f : Series) :
    scaled a b f n = mix f (n+1) (scaled a b unitSeries) n := by
  rw [← move_scaled]
  apply local_scaled
  intro i hi
  rw [mix_unit,if_pos (by omega)]

private theorem mix_witness (f g : Series) (t n : Nat)
    (h : mix f t g n % 2 = 1) :
    ∃ d ≤ n, f d % 2 = 1 ∧ g (n-d) % 2 = 1 := by
  induction t with
  | zero => simp [mix] at h
  | succ t ih =>
    simp only [mix] at h
    split at h
    · rename_i ht
      by_cases c : mix f t g n % 2 = 1
      · exact ih c
      · have e : (f t * g (n-t)) % 2 = 1 := by omega
        rw [Int.mul_emod] at e
        rcases (show f t % 2 = 0 ∨ f t % 2 = 1 by omega) with p | p
        · simp [p] at e
        · simp [p] at e
          exact ⟨t,ht,p,e⟩
    · apply ih; simpa using h

/-- Dilation by the positive integer a, including its zero coefficients. -/
def stretch (a : Nat) (f : Series) : Series :=
  fun i => if a ∣ i then f (i/a) else 0

private theorem stretch_strip (a j : Nat) (ha : 0 < a) (f : Series) :
    strip (a*j) (stretch a f) = stretch a (strip j f) := by
  funext i
  unfold strip stretch
  by_cases hi : a ∣ i
  · obtain ⟨m,rfl⟩ := hi
    rw [if_pos (Nat.dvd_mul_right a m),Nat.mul_div_cancel_left _ ha,
        ← Nat.mul_sub,if_pos (Nat.dvd_mul_right a _),Nat.mul_div_cancel_left _ ha]
    simp only [Nat.mul_le_mul_left_iff ha,if_pos (Nat.dvd_mul_right a m)]
  · rw [if_neg hi]
    split
    · rename_i le
      have hz : ¬a ∣ i-a*j := by
        intro hd
        exact hi ((Nat.dvd_sub_iff_left le (Nat.dvd_mul_right _ _)).mp hd)
      rw [if_neg hz,Int.sub_zero]
    · simp

theorem scaled_stretch (a b : Nat) (ha : 0 < a) (f : Series) :
    scaled a b (stretch a f) = stretch a (euler b f) := by
  induction b generalizing f with
  | zero => rfl
  | succ b ih => rw [scaled,euler,stretch_strip _ _ ha,ih]

private theorem stretch_unit (a : Nat) (ha : 0 < a) :
    stretch a unitSeries = unitSeries := by
  funext i
  unfold stretch unitSeries
  split
  · rename_i h
    obtain ⟨m,rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ ha]
    simp only [Nat.mul_eq_zero, Nat.ne_of_gt ha, false_or]
  · rename_i h
    rw [if_neg (show i ≠ 0 by intro e; subst i; simp at h)]

/-- If the masked eta coefficient is odd, an odd delayed output in the
    same dyadic class contributes at an odd coefficient of the Euler product. -/
theorem odd_source (js : List Nat) (k b n : Nat) (hn : n ≤ b)
    (h : mask js (power b (2^k-1) unitSeries) n % 2 = 1) :
    ∃ d g : Nat, n = d + 2^k*g ∧ delayed d js % 2 = 1 ∧
      euler b unitSeries g % 2 = 1 := by
  rw [← convolution js k b n hn,expansion] at h
  obtain ⟨d,hd,h1,h2⟩ := mix_witness _ _ _ _ h
  have ha := Nat.two_pow_pos k
  have eq := scaled_stretch (2^k) b ha unitSeries
  rw [stretch_unit _ ha] at eq
  rw [eq,stretch] at h2
  split at h2
  · rename_i hdv
    have mul := Nat.mul_div_cancel' hdv
    exact ⟨d,(n-d)/2^k,by omega,by omega,h2⟩
  · simp at h2


theorem frequency (js : List Nat) (b n : Nat) (hn : n ≤ b) :
    euler b (fun i => (delayed i js : Int)) n = (js.count n : Int) := by
  rw [← mask_partition,mask_euler]
  induction js with
  | nil => simp [mask]
  | cons j js ih =>
    have q : euler b P (n-j) = if n-j=0 then 1 else 0 :=
      partition_inverse b (n-j) (by omega)
    simp only [mask,q,ih,List.count_cons,beq_iff_eq]
    repeat' first | omega | split

theorem frequency_zero (js : List Nat) (b : Nat) (hp : ∀ j ∈ js, 0 < j) :
    euler b (fun i => (delayed i (0::js) : Int)) 0 = 1 := by
  have h : 0 ∉ js := fun hz => Nat.lt_irrefl 0 (hp 0 hz)
  rw [frequency _ _ _ (Nat.zero_le _)]
  simp [List.count_cons,List.count_eq_zero_of_not_mem h]

theorem frequency_past (js : List Nat) (b n : Nat) (hn : n ≤ b)
    (hl : ∀ j ∈ js, j < n) :
    euler b (fun i => (delayed i js : Int)) n = 0 := by
  have h : n ∉ js := fun hz => Nat.lt_irrefl n (hl n hz)
  rw [frequency _ _ _ hn,List.count_eq_zero_of_not_mem h]
  rfl

end PartitionFilter.Conv
