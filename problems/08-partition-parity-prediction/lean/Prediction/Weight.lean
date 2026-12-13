import Prediction.Cauchy

namespace PartitionFilter.LogD
open Ordinary

def supp (b : Nat) (f : Series) :=
  (List.range (b+1)).filter (fun i => decide (f i%2=1))

theorem mem_supp {b i : Nat} {f : Series} :
    i ∈ supp b f ↔ i ≤ b ∧ f i % 2 = 1 := by
  simp only [supp,List.mem_filter,List.mem_range,decide_eq_true_eq,Nat.lt_succ_iff]

theorem supp_nodup (b : Nat) (f : Series) : (supp b f).Nodup :=
  List.Pairwise.filter _ List.nodup_range

theorem length_bound {xs ys : List Nat} (h : xs.Nodup) (le : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨an,un⟩ := List.nodup_cons.mp h
    have mem := le (List.mem_cons_self (a:=a) (l:=xs))
    have low := ih (ys:=ys.erase a) un (by
      intro x hx
      have ne : x ≠ a := by intro e; subst x; exact an hx
      exact (List.mem_erase_of_ne ne).mpr (le (List.mem_cons_of_mem _ hx)))
    rw [List.length_erase_of_mem mem] at low
    have pos := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

private theorem odd_pair (f g : Series) (n : Nat) (h : mul f g n % 2 = 1) :
    ∃ i j : Nat, i+j=n ∧ f i%2=1 ∧ g j%2=1 := by
  have aux (x y : Int) (he : (x*y)%2=1) : x%2=1 ∧ y%2=1 := by
    rw [Int.mul_emod] at he
    by_cases hz : x%2=0
    · simp [hz] at he
    · by_cases hy : y%2=0
      · simp [hy] at he
      · omega
  induction n generalizing f with
  | zero => exact ⟨0,0,rfl,aux _ _ h⟩
  | succ n ih =>
    rw [mul] at h
    by_cases e : (f 0 * g (n+1))%2=1
    · exact ⟨0,n+1,by omega,aux _ _ e⟩
    · obtain ⟨i,j,ij,fi,gj⟩ := ih (tl f) (by omega)
      exact ⟨i+1,j,by omega,fi,gj⟩

theorem mul_support (b : Nat) (f g : Series) :
    (supp b (mul f g)).length ≤ (supp b f).length * (supp b g).length := by
  let pairs := fun xs ys : List Nat => xs.flatMap (fun i => ys.map (fun j => i+j))
  have len (xs ys : List Nat) : (pairs xs ys).length = xs.length * ys.length := by
    induction xs with
    | nil => simp [pairs]
    | cons x xs ih =>
      unfold pairs at *
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
        Nat.add_mul,Nat.one_mul,Nat.add_comm]
  rw [← len]
  apply length_bound (supp_nodup _ _)
  intro n hn
  obtain ⟨le,od⟩ := mem_supp.mp hn
  obtain ⟨i,j,ij,fi,gj⟩ := odd_pair _ _ _ od
  exact List.mem_flatMap.mpr ⟨i,mem_supp.mpr ⟨by omega,fi⟩,
    List.mem_map.mpr ⟨j,mem_supp.mpr ⟨by omega,gj⟩,ij⟩⟩

theorem square_bit (f : Series) (n : Nat) :
    mul f f n % 2 = if n%2=0 then f (n/2)%2 else 0 := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    cases n with
    | zero =>
      rw [mul,Int.mul_emod]
      rcases (show f 0%2=0 ∨ f 0%2=1 by omega) with h | h <;> simp [h]
    | succ n =>
      rw [mul]
      cases n with
      | zero =>
        rw [mul, show (0 : Nat)+1=1 from rfl,show tl f 0 = f 1 from rfl,Int.mul_comm (f 1) (f 0)]
        omega
      | succ n =>
        rw [mul_right (tl f) f n,show tl f (n+1) = f (n+1+1) from rfl,
          Int.mul_comm (f (n+1+1)) (f 0)]
        have q := ih n (by omega) (tl f)
        unfold tl at *
        rw [show (n+1+1)/2=n/2+1 by omega]
        split at q <;> split <;> omega

theorem square_support (b : Nat) (f : Series) :
    (supp b (mul f f)).length ≤ (supp b f).length := by
  rw [← List.length_map (f:=fun i : Nat => 2*i) (as:=supp b f)]
  apply length_bound (supp_nodup _ _)
  intro n hn
  obtain ⟨le,od⟩ := mem_supp.mp hn
  rw [square_bit] at od
  split at od
  · exact List.mem_map.mpr ⟨n/2,mem_supp.mpr ⟨by omega,od⟩,by omega⟩
  · omega

theorem deriv_support (b : Nat) (f : Series) :
    (supp b (deriv f)).length ≤ (supp b f).length := by
  apply length_bound (supp_nodup _ _)
  intro n hn
  obtain ⟨le,od⟩ := mem_supp.mp hn
  unfold deriv at od
  rw [Int.mul_emod] at od
  by_cases hz : f n%2=0
  · simp [hz] at od
  · exact mem_supp.mpr ⟨le,by omega⟩

theorem add_support (b : Nat) (f g : Series) :
    (supp b (add f g)).length ≤ (supp b f).length + (supp b g).length := by
  rw [← List.length_append]
  apply length_bound (supp_nodup _ _)
  intro n hn
  obtain ⟨le,od⟩ := mem_supp.mp hn
  unfold add at od
  rw [List.mem_append,mem_supp,mem_supp]
  omega

end PartitionFilter.LogD
