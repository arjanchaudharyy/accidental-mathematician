import Prediction.Convolution

namespace PartitionFilter.Pent
open Ordinary

/-- Coefficient of the series sum over j of q^(aj) times f times
    the j consecutive Euler factors starting at k. -/
def tailS (k a : Nat) (f : Series) (n : Nat) : Int :=
  if 0 < a ∧ a ≤ n then f n + tailS (k+1) a (strip k f) (n-a)
  else f n
termination_by n

theorem telescope (k a : Nat) (ha : 0 < a) (f : Series) (n : Nat) :
    tailS k a (strip a f) n = f n -
      if a+k ≤ n then tailS k (a+1) f (n-(a+k)) else 0 := by
  induction n using Nat.strongRecOn generalizing k f with
  | ind n ih =>
    rw [tailS]
    by_cases h : a ≤ n
    · rw [if_pos ⟨ha,h⟩,shift_mul,ih (n-a) (by omega)]
      simp only [strip,if_pos h]
      split
      · rename_i e
        conv => rhs; rw [if_pos (show a+k ≤ n by omega),tailS]
        simp only [Nat.sub_sub,show a+(a+(k+1))=a+k+(a+1) by omega]
        repeat' first | omega | split
      · repeat' first | omega | split
    · simp [h,show ¬ a+k ≤ n by omega,strip]

theorem step (k : Nat) (hk : 0 < k) (f : Series) (n : Nat) :
    tailS k k f n = f n + (if k ≤ n then f (n-k) else 0) -
      if 3*k+1 ≤ n then tailS (k+1) (k+1) f (n-(3*k+1)) else 0 := by
  rw [tailS]
  by_cases h : k ≤ n
  · rw [if_pos ⟨hk,h⟩,telescope _ _ hk, Nat.sub_sub,
        show k+(k+(k+1)) = 3*k+1 by omega]
    repeat' first | omega | split
  · simp [h,show ¬ 3*k+1 ≤ n by omega]

private theorem next (k : Nat) (f : Series) :
    euler (k+1) f = strip (k+1) (euler k f) := by
  have aux (j d : Nat) : strip j (euler d f) = euler d (strip j f) := by
    induction d generalizing f with
    | zero => rfl
    | succ d ih => rw [euler,euler,ih,shift_mul]
  rw [euler,aux]

theorem expand (b n : Nat) (hn : n ≤ b) (k : Nat) (hk : k ≤ b) (f : Series) :
    euler b f n = euler k f n -
      if k+1 ≤ n then tailS (k+1) 1 (euler k f) (n-(k+1)) else 0 := by
  by_cases hkb : k=b
  · subst k; simp [show ¬ b+1 ≤ n by omega]
  · rw [expand b n hn (k+1) (by omega) f,next]
    by_cases h : k+1 ≤ n
    · conv => rhs; rw [if_pos h,tailS]
      simp only [strip,Nat.sub_sub,if_pos h]
      repeat' first | omega | split
    · simp [strip,h,show ¬ k+1+1 ≤ n by omega]

termination_by b-k
decreasing_by omega

theorem start (b n : Nat) (hn : n ≤ b) (f : Series) :
    euler b f n = f n - if 1 ≤ n then tailS 1 1 f (n-1) else 0 :=
  expand b n hn 0 (Nat.zero_le _) f

def g : Nat → Nat
  | 0 => 0
  | k+1 => g k + (3*k+1)

theorem formula (k : Nat) : 2*g k + k = 3*(k*k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [g,Nat.succ_mul k,Nat.mul_succ k]; omega

def pairs (k : Nat) : Nat → List Nat
  | 0 => []
  | m+1 => g k :: (g k+k) :: pairs (k+1) m

theorem pentagonal (k m n : Nat) (hk : 0 < k) (hn : n < g (k+m)) (f : Series) :
    Conv.mask (pairs k m) f n % 2 =
      (if g k ≤ n then tailS k k f (n-g k) else 0) % 2 := by
  induction m generalizing k with
  | zero => simp at hn; simp [pairs,Conv.mask,show ¬ g k ≤ n by omega]
  | succ m ih =>
    have e := ih (k+1) (by omega) (by rw [show k+1+m=k+(m+1) by omega];exact hn)
    rw [g] at e
    simp only [pairs,Conv.mask,Conv.mask]
    by_cases h : g k ≤ n
    · rw [if_pos h,if_pos h,step _ hk,Nat.sub_sub,Nat.sub_sub]
      split at e <;> repeat' first | omega | split
    · rw [if_neg (show ¬ g k+(3*k+1) ≤ n by omega)] at e
      simp [h,show ¬ g k+k ≤ n by omega,e]

theorem expansion (b m n : Nat) (hb : n ≤ b) (hn : n < g (1+m)) (f : Series) :
    euler b f n % 2 = Conv.mask (0::pairs 1 m) f n % 2 := by
  have h := pentagonal 1 m n (by decide) hn f
  rw [show g 1=1 by rfl] at h
  simp only [start b n hb,Conv.mask,if_pos (Nat.zero_le n),Nat.sub_zero]
  omega

theorem distinct (k m : Nat) (hk : 0 < k) :
    (pairs k m).Nodup ∧ (pairs k m).length = 2*m ∧
    ∀ j ∈ pairs k m, g k ≤ j := by
  induction m generalizing k with
  | zero => simp [pairs]
  | succ m ih =>
    obtain ⟨nd,len,low⟩ := ih (k+1) (by omega)
    rw [g] at low
    have a : g k ∉ pairs (k+1) m := fun h => by have := low _ h; omega
    have b : g k+k ∉ pairs (k+1) m := fun h => by have := low _ h; omega
    simp only [pairs,List.nodup_cons,List.mem_cons,List.length_cons,len]
    refine ⟨⟨by simp [a,show g k ≠ g k+k by omega],b,nd⟩,by omega,?_⟩
    intro j hj
    rcases hj with rfl|rfl|h
    · omega
    · omega
    · have := low _ h; omega

/-- One wrong prediction at zero, followed by perfect prediction until
    the next omitted pentagonal number. -/
theorem one_error (m n : Nat) (hn : n < g (1+m)) :
    delayed n (0::pairs 1 m) % 2 = if n=0 then 1 else 0 := by
  have h := expansion n m n (Nat.le_refl _) hn P
  rw [Conv.mask_partition,partition_inverse n n (Nat.le_refl _)] at h
  dsimp only at h
  split at h <;> split <;> omega

theorem obstruction (m : Nat) :
    ∃ js : List Nat, js.Nodup ∧ js.length = 2*m ∧ (∀ j ∈ js, 0 < j) ∧
      ∀ n, 2*n < 3*m*m+5*m+2 → delayed n (0::js) % 2 = if n=0 then 1 else 0 := by
  obtain ⟨nd,len,h⟩ := distinct 1 m (by decide)
  refine ⟨pairs 1 m,nd,len,h,?_⟩
  intro n hn
  apply one_error
  have e := formula (1+m)
  rw [Nat.add_mul 1 m,Nat.one_mul,Nat.mul_add m,Nat.mul_one] at e
  rw [Nat.mul_assoc] at hn
  omega

end PartitionFilter.Pent
