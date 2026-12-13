import Prediction.LogDerivative
import Prediction.Isolation
import Prediction.SquareOdd
import Prediction.TailFinite
import Prediction.Convolution
import Prediction.PeriodicLoss

namespace PartitionFilter.LogD
open Ordinary

def Quiet (b L : Nat) (f : Series) := ∀ i, L < i → i ≤ b → f i % 2 = 0

theorem product {b L K : Nat} {f g : Series} (hf : Quiet b L f) (hg : Quiet b K g) :
    Quiet b (L+K) (mul f g) := by
  intro n hn le
  apply mul_even
  intro i hi
  rw [Int.mul_emod]
  by_cases h : L < i
  · simp [hf i h (by omega)]
  · simp [hg (n-i) (by omega) (by omega)]

theorem derivative {b L : Nat} {f : Series} (hf : Quiet b L f) :
    Quiet b L (deriv f) := by
  intro i hi le
  unfold deriv
  rw [Int.mul_emod,hf i hi le]
  simp

theorem survive (C : Series) (L k : Nat) (c0 : C 0 = 1)
    (cl : Quiet (k*k) L C) (odd : ∀ i, i%2=1 → C i%2=0)
    (hk : L < k) (ho : k%2=1) :
    mul C (sums (k*k)) (k*k) % 2 = 1 := by
  have pk : 0 < k*k := Nat.mul_pos (by omega) (by omega)
  apply Eq.trans (mul_tail_even C (sums (k*k)) (k*k) ?_)
  · rw [sums_sigma _ _ (by omega),if_neg (by omega : k*k ≠ 0)]
    exact isolated_term C (by omega) k ho
  · intro i hi hle
    rw [sums_sigma _ _ (by omega),Int.mul_emod]
    split
    · simp
    · by_cases h : L < i
      · simp [cl i h hle]
      · by_cases e : i%2=1
        · simp [odd i e]
        · have hz := sigma_gap k i ho hi (by omega) (by omega)
          have hh : (sigma (k*k-i) : Int)%2=0 := by omega
          simp [hh]

theorem impossible (f : Series) (L M k : Nat) (hk : (L+M)+(L+M) < k)
    (ho : k%2=1) (h0 : f 0=1) (he : euler (k*k) f 0 = 1)
    (hf : Quiet (k*k) L f) (hb : Quiet (k*k) M (euler (k*k) f)) : False := by
  let B := euler (k*k) f
  let H := mul f B
  have hH : Quiet (k*k) (L+M) H := product hf hb
  have sq : Quiet (k*k) ((L+M)+(L+M)) (mul H H) := product hH hH
  have hH0 : H 0 = 1 := by simp [H,B,mul,h0,he]
  have s := survive (mul H H) _ k (by simp [mul,hH0]) sq (square_even H) hk ho
  have eq := congrArg (fun z => mul z H) (clear (k*k) f)
  dsimp only at eq
  rw [plus,comm (mul H (sums (k*k))) H,← assoc H H] at eq
  have atK := congrFun eq (k*k)
  have kk := Nat.mul_le_mul_left k (show 1 ≤ k by omega)
  rw [Nat.mul_one] at kk
  have l := product (product (derivative hf) hb) hH (k*k) (by omega) (by omega)
  have r := product (product (derivative hb) hf) hH (k*k) (by omega) (by omega)
  unfold add at atK
  omega

theorem hits (js : List Nat) (L M k : Nat)
    (hp : ∀ j ∈ js, 0 < j) (hm : ∀ j ∈ js, j ≤ M)
    (hk : (L+M)+(L+M) < k) (ho : k%2=1) :
    ∃ i, L < i ∧ i ≤ k*k ∧ delayed i (0::js) % 2 = 1 := by
  let f : Series := fun i => delayed i (0::js)
  have z := Conv.frequency_zero js (k*k) hp
  have h0 : f 0 = 1 := by
    have aux : delayed 0 js = 0 := by
      clear z hm f
      induction js with
      | nil => rfl
      | cons a as ih =>
        simp only [List.mem_cons,forall_eq_or_imp] at hp
        rw [delayed,if_neg (by omega : ¬a ≤ 0),ih hp.2]
    simp [f,delayed,aux,Ordinary.p,partitions,enumerate]
  apply Classical.byContradiction
  intro bad
  apply impossible f L M k hk ho h0 z
  · intro i hi le
    have n : delayed i (0::js)%2 ≠ 1 := fun e => bad ⟨i,hi,le,e⟩
    unfold f
    omega
  · intro i hi le
    unfold f
    rw [Conv.frequency_past _ _ _ le (by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · omega
      · exact Nat.lt_of_le_of_lt (hm j hj) hi)]
    rfl

/-- A single uniform quadratic horizon for all lag lists of bounded memory. -/
def horizon (L M T : Nat) := (2*(L+M+2*T)+1)^2

theorem mistake (js : List Nat) (L M T : Nat) (g : Nat → Nat)
    (hp : ∀ j ∈ js, 0 < j) (hm : ∀ j ∈ js, j ≤ M)
    (ht : 0 < T) (hg : ∀ i, g (i+T)%2 = g i%2) :
    ∃ i, L < i ∧ i ≤ horizon L M T ∧ delayed i (0::js)%2 ≠ g i%2 := by
  let ls := js ++ (0::js).map (fun j => j+T)
  have valid (j : Nat) (hj : j ∈ ls) : 0 < j ∧ j ≤ M+T := by
    rcases List.mem_append.mp hj with h|h
    · have := hm j h
      exact ⟨hp j h,by omega⟩
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      rcases List.mem_cons.mp ha with rfl|ha
      · omega
      · have := hm a ha
        omega
  obtain ⟨i,hi,le,w⟩ := hits ls (L+T) (M+T) (2*(L+M+2*T)+1)
    (fun j h => (valid j h).1) (fun j h => (valid j h).2) (by omega) (by omega)
  change delayed i ((0::js) ++ (0::js).map (fun j => j+T))%2=1 at w
  rw [delayed_append,shifted,if_pos (by omega : T ≤ i)] at w
  have q := hg (i-T)
  rw [show i-T+T=i by omega] at q
  rw [← Nat.pow_two] at le
  by_cases a : delayed i (0::js)%2 = g i%2
  · exact ⟨i-T,by omega,Nat.le_trans (Nat.sub_le _ _) le, by omega⟩
  · exact ⟨i,by omega,le,a⟩

def cutoff (M T : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => horizon (cutoff M T t) M T + 1

theorem repeated (js : List Nat) (M T : Nat) (g : Nat → Nat)
    (hp : ∀ j ∈ js, 0 < j) (hm : ∀ j ∈ js, j ≤ M)
    (ht : 0 < T) (hg : ∀ i, g (i+T)%2 = g i%2) (t n : Nat) (hn : cutoff M T t ≤ n) :
    t ≤ errors 1 0 (output (0::js)) g n := by
  induction t generalizing n with
  | zero => omega
  | succ t ih =>
    obtain ⟨i,h,l,e⟩ := mistake js (cutoff M T t) M T g hp hm ht hg
    rw [cutoff] at hn
    apply Nat.le_trans _ (mono 1 0 (output (0::js)) g (show i+1 ≤ n by omega))
    rw [errors,if_pos (show i%1=0 ∧ output (0::js) i%2 ≠ g i%2 from ⟨by omega,e⟩)]
    exact Nat.succ_le_succ (ih i (by omega))

theorem explicit (M T t : Nat) :
    64*(cutoff M T t + M + 2*T + 1) ≤ (64*(M + 2*T + 1))^(2^t) := by
  induction t with
  | zero => simp [cutoff]
  | succ t ih =>
    rw [Nat.pow_succ, Nat.pow_mul,cutoff,horizon]
    apply Nat.le_trans _ (Nat.pow_le_pow_left ih 2)
    let z := cutoff M T t + M + 2*T + 1
    have h : z ≤ z^2 := by
      have u := Nat.mul_le_mul_left z (show 1 ≤ z by unfold z; omega)
      rw [Nat.mul_one] at u
      rw [Nat.pow_two]; exact u
    have b := Nat.pow_le_pow_left (show 2*(cutoff M T t+M+2*T)+1 ≤ 2*z by unfold z; omega) 2
    rw [Nat.mul_pow] at b
    change _ ≤ (64*z)^2
    rw [Nat.mul_pow]
    have w : M+2*T+1 ≤ z := by unfold z; omega
    omega

theorem uniform (M T t n : Nat) (ht : 0 < T)
    (hn : (64*(M + 2*T + 1))^(2^t) ≤ n) :
    ∀ (js : List Nat) (g : Nat → Nat), (∀ j ∈ js, 0 < j) → (∀ j ∈ js, j ≤ M) →
    (∀ i, g (i+T)%2 = g i%2) → t ≤ errors 1 0 (output (0::js)) g n := by
  intro js g hp hm hg
  have := explicit M T t
  exact repeated js M T g hp hm ht hg t n (by omega)

end PartitionFilter.LogD
