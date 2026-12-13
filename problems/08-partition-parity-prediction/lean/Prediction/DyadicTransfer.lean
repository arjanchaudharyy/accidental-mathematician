import Prediction.Flip

namespace PartitionFilter.Pent
open Ordinary LogD

/-- Restriction to u modulo a, with the index rescaled. -/
def sectionAt (a u : Nat) (f : Series) : Series := fun i => f (a*i+u)

theorem section_strip (a u j : Nat) (hu : u<a) (f : Series) :
    sectionAt a u (strip (a*j) f) = strip j (sectionAt a u f) := by
  funext i
  simp only [sectionAt,strip]
  by_cases h : j ≤ i
  · have le := Nat.mul_le_mul_left a h
    rw [if_pos h,if_pos (by omega : a*j ≤ a*i+u),Nat.mul_sub]
    rw [show a*i+u-a*j=a*i-a*j+u by omega]
  · have le := Nat.mul_le_mul_left a (show i+1 ≤ j by omega)
    rw [Nat.mul_succ] at le
    rw [if_neg h,if_neg (by omega : ¬a*j ≤ a*i+u)]

theorem section_scaled (a u b : Nat) (hu : u<a) (f : Series) :
    sectionAt a u (Conv.scaled a b f) = euler b (sectionAt a u f) := by
  induction b generalizing f with
  | zero => rfl
  | succ b ih => rw [Conv.scaled,ih,section_strip _ _ _ hu,euler]

def sectionP (js : List Nat) (a u : Nat) : Series :=
  fun i => (delayed (a*i+u) js : Int)

def source (js : List Nat) (k b : Nat) :=
  Conv.mask js (Conv.power b (2^k-1) Conv.unitSeries)

theorem section_identity (js : List Nat) (k b u i : Nat) (hu : u<2^k)
    (le : 2^k*i+u ≤ b) :
    euler b (sectionP js (2^k) u) i % 2 = source js k b (2^k*i+u) % 2 := by
  have e := section_scaled (2^k) u b hu (fun j => (delayed j js : Int))
  exact (congrArg (fun x : Int => x%2) (congrFun e.symm i)).trans
    (Conv.convolution js k b _ le)

def indices (f : Series) (n v : Nat) :=
  (List.range n).filter (fun i => decide (f i%2=(v : Int)))

theorem in_indices (f : Series) (n v i : Nat) :
    i ∈ indices f n v ↔ i<n ∧ f i%2=(v : Int) := by simp [indices]

theorem mask_witness (xs : List Nat) (f : Series) (i : Nat)
    (h : Conv.mask xs f i % 2 = 1) :
    ∃ x ∈ xs, x ≤ i ∧ f (i-x)%2=1 := by
  induction xs with
  | nil => simp [Conv.mask] at h
  | cons x xs ih =>
    simp only [Conv.mask] at h
    by_cases c : Conv.mask xs f i % 2 = 1
    · obtain ⟨y,hy,a,b⟩ := ih c
      exact ⟨y,List.mem_cons_of_mem _ hy,a,b⟩
    · split at h
      · exact ⟨x,by simp,by omega,by omega⟩
      · omega

theorem mask_agree (xs : List Nat) (f : Series) (n i : Nat) (hi : i<n)
    (h : i ∉ sumsList xs (indices f n 0)) :
    Conv.mask xs f i % 2 = Conv.mask xs ones i % 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold sumsList at h
    rw [List.flatMap_cons,List.mem_append] at h
    have e := ih (fun a => h (.inr a))
    have odd (l : x ≤ i) : f (i-x) % 2 ≠ 0 := by
      intro a
      exact h (.inl (List.mem_map.mpr ⟨i-x,(in_indices ..).mpr
        ⟨by omega,by simpa using a⟩,by omega⟩))
    simp only [Conv.mask,ones] at *
    split <;> omega

theorem blocks (m : Nat) : 2*g (1+m)=3*(m*m)+5*m+2 := by
  have h := formula (1+m)
  rw [Nat.add_mul 1 m,Nat.one_mul,Nat.mul_add m,Nat.mul_one] at h
  omega

theorem lane_count (m : Nat) : (lanes m).length = 2*m+1 := by
  rw [lanes,List.length_cons,(distinct 1 m (by decide)).2.1]

def block (m : Nat) := g (1+m)

theorem dense_transfer (m : Nat) (f r : Series)
    (he : ∀ i < block m, Conv.mask (lanes m) f i % 2 = r i % 2) :
    (m+1)*(m+1) ≤ (indices r (block m) 1).length +
      (2*m+1)*(indices f (block m) 0).length := by
  have h : List.range (block m) ⊆ gaps 1 m ++ indices r (block m) 1 ++
      sumsList (lanes m) (indices f (block m) 0) := by
    intro i hi
    have lt := List.mem_range.mp hi
    rw [List.mem_append,List.mem_append]
    by_cases gap : i ∈ gaps 1 m
    · exact .inl (.inl gap)
    by_cases err : i ∈ sumsList (lanes m) (indices f (block m) 0)
    · exact .inr err
    apply Or.inl; apply Or.inr; apply (in_indices ..).mpr
    refine ⟨lt,?_⟩
    rw [← he i lt,mask_agree _ _ _ i lt err]
    have a := outside 1 m i gap
    simp only [lanes,Conv.mask,ones,if_pos (Nat.zero_le i)] at *
    omega
  have le := length_bound List.nodup_range h
  rw [List.length_range,List.length_append,List.length_append,sums_length,lane_count] at le
  have gg := gaps_length 1 m
  have e := blocks m
  rw [Nat.succ_mul m,Nat.mul_succ m]
  unfold block at *
  omega

theorem section_mask (js : List Nat) (k m b u i : Nat) (hu : u<2^k)
    (hb : 2^k*block m ≤ b) (hi : i<block m) :
    Conv.mask (lanes m) (sectionP js (2^k) u) i % 2 =
    sectionAt (2^k) u (source js k b) i % 2 := by
  have le := Nat.mul_le_mul_left (2^k) (show i+1 ≤ block m from hi)
  rw [Nat.mul_succ] at le
  have h := Nat.mul_le_mul_right i (Nat.two_pow_pos k)
  rw [Nat.one_mul] at h
  exact (expansion b m i (by omega) hi _).symm.trans (section_identity js k b u i hu (by omega))

theorem dyadic_even (js : List Nat) (k m b u : Nat) (hu : u<2^k)
    (hb : 2^k*block m ≤ b) :
    (m+1)*(m+1) ≤ (indices (sectionAt (2^k) u (source js k b)) (block m) 1).length +
      (2*m+1)*(indices (sectionP js (2^k) u) (block m) 0).length :=
  dense_transfer _ _ _ (section_mask js k m b u · hu hb ·)

theorem dyadic_odd (js : List Nat) (k m b u : Nat) (hu : u<2^k)
    (hb : 2^k*block m ≤ b) :
    (indices (sectionAt (2^k) u (source js k b)) (block m) 1).length ≤
      (2*m+1)*(indices (sectionP js (2^k) u) (block m) 1).length := by
  rw [← lane_count m,← sums_length]
  apply length_bound (List.nodup_range.filter _)
  intro i hi
  obtain ⟨lt,bit⟩ := (in_indices ..).mp hi
  rw [← section_mask js k m b u i hu hb lt] at bit
  obtain ⟨x,hx,le,h⟩ := mask_witness _ _ _ bit
  exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr
    ⟨i-x,(in_indices ..).mpr ⟨by omega,h⟩,by omega⟩⟩

theorem source_pair (js : List Nat) (m n : Nat) (hn : n < block m) :
    source js 1 (block m) n % 2 = 1 →
    ∃ j ∈ js, ∃ x ∈ lanes m, n = j+x := by
  intro h
  obtain ⟨j,hj,le,w⟩ := mask_witness _ _ _ h
  change euler (block m) Conv.unitSeries (n-j) % 2 = 1 at w
  rw [expansion _ m _ (by omega) (by change n-j < block m;omega)] at w
  obtain ⟨x,hx,lx,hv⟩ := mask_witness _ _ _ w
  refine ⟨j,hj,x,hx,?_⟩
  unfold Conv.unitSeries at hv
  split at hv <;> omega

theorem half_support (js : List Nat) (m u : Nat) (hu : u<2) :
    (indices (sectionAt 2 u (source js 1 (block (2*m+1)))) (block m) 1).length ≤
      js.length*(4*m+3) := by
  have e : 2*block m ≤ block (2*m+1) := by
    have a := blocks (2*m+1)
    rw [Nat.succ_mul (2*m),Nat.mul_succ (2*m),Nat.mul_mul_mul_comm 2 m 2 m] at a
    have := blocks m
    unfold block; omega
  let xs := (sumsList js (lanes (2*m+1))).map (fun i => i/2)
  have sz : xs.length=js.length*(4*m+3) := by
    unfold xs; rw [List.length_map,sums_length,lane_count,show 2*(2*m+1)+1=4*m+3 by omega]
  rw [← sz]
  apply length_bound (List.nodup_range.filter _)
  intro i hi
  obtain ⟨lt,w⟩ := (in_indices ..).mp hi
  obtain ⟨j,hj,x,hx,eq⟩ := source_pair js (2*m+1) (2*i+u) (by omega) w
  exact List.mem_map.mpr ⟨j+x,List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr ⟨x,hx,rfl⟩⟩,by omega⟩

theorem half_even (js : List Nat) (m u : Nat) (hu : u<2) :
    (m+1)*(m+1) ≤ js.length*(4*m+3) +
      (2*m+1)*(indices (sectionP js 2 u) (block m) 0).length := by
  have e : 2*block m ≤ block (2*m+1) := by
    have a := blocks (2*m+1)
    rw [Nat.succ_mul (2*m),Nat.mul_succ (2*m),Nat.mul_mul_mul_comm 2 m 2 m] at a
    have := blocks m
    unfold block; omega
  exact Nat.le_trans (dyadic_even js 1 m _ u hu e)
    (Nat.add_le_add_right (half_support js m u hu) _)

theorem half_uniform (js : List Nat) (m u : Nat) (hu : u<2)
    (short : 8*js.length ≤ m+1) :
    m+1 ≤ 4*(indices (sectionP js 2 u) (block m) 0).length := by
  have h := half_even js m u hu
  let A := (indices (sectionP js 2 u) (block m) 0).length
  have a := Nat.mul_le_mul_right (m+1) short
  rw [Nat.mul_assoc] at a
  have b := Nat.mul_le_mul_left js.length (show 4*m+3 ≤ 4*(m+1) by omega)
  rw [Nat.mul_left_comm js.length] at b
  have c := Nat.mul_le_mul_right A (show 2*m+1 ≤ 2*(m+1) by omega)
  rw [Nat.mul_assoc] at c
  apply Nat.le_of_mul_le_mul_left _ (show 0<m+1 by omega)
  rw [Nat.mul_left_comm (m+1) 4]
  unfold A at *
  omega

/-- The square equation used in the prime covering step, with multiplier M.
    k is even in the paper, so 2^k is a square. -/
theorem square_cover (js : List Nat) (k m b u i M p r : Nat)
    (hu : u<2^k) (hb : 2^k*block m ≤ b) (hi : i<block m)
    (hr : 3*r+1=2^k) (he : M*p = 8*(2^k*i+u)+r)
    (hit : source js k b (2^k*i+u) % 2 = 1) :
    ∃ j < block m, ∃ z : Nat, delayed (2^k*j+u) js % 2 = 1 ∧
      3*(M*p)+1 = 24*(2^k*j+u) + 2^k*(z*z) := by
  have odd := (section_mask js k m b u i hu hb hi).trans hit
  obtain ⟨x,hx,le,bit⟩ := mask_witness _ _ _ odd
  obtain ⟨z,hz⟩ := (roots m x hx).2
  refine ⟨i-x,by omega,z,?_,?_⟩
  · unfold sectionP at bit; omega
  · rw [hz,Nat.mul_add (2^k) (24*x),Nat.mul_one,Nat.mul_left_comm (2^k) 24,
      Nat.mul_sub]
    have := Nat.mul_le_mul_left (2^k) le
    omega
end PartitionFilter.Pent
