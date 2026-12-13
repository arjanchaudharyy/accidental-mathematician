import Prediction.OddDivisors

namespace PartitionFilter

/-- At an odd square, the divisor sum has odd parity. -/
theorem sigma_square (k : Nat) (ho : k % 2 = 1) :
    sigma (k*k) % 2 = 1 := by
  have sq : (k*k)%2 = 1 := by rw [Nat.mul_mod,ho]
  exact (sigma_odd _ sq).mpr ⟨k,rfl⟩

/-- On the even offsets strictly below k only offset zero can hit a square. -/
theorem sigma_gap (k i : Nat) (ho : k % 2 = 1)
    (hi : 0 < i) (small : i < k) (ev : i % 2 = 0) :
    sigma (k*k-i) % 2 = 0 := by
  have sq : (k*k)%2 = 1 := by rw [Nat.mul_mod,ho]
  have bound : k ≤ k*k := by
    have := Nat.mul_le_mul_left k (show 1 ≤ k by omega)
    simpa using this
  by_cases h : sigma (k*k-i) % 2 = 1
  · obtain ⟨j, hj⟩ := (sigma_odd _ (by omega : (k*k-i)%2 = 1)).mp h
    have lt : j < k := by
      apply Nat.lt_of_not_ge
      intro hn
      have le : k ≤ j := by omega
      have := Nat.mul_le_mul le le
      omega
    have h1 := Nat.mul_le_mul_right k (show j+1 ≤ k from lt)
    rw [Nat.add_mul,Nat.one_mul] at h1
    have h2 := Nat.mul_le_mul_left j (Nat.le_of_lt lt)
    omega
  · omega

/-- Every positive offset in the convolution vanishes modulo two.
The constant coefficient is used only in the surviving term. -/
theorem isolate (C : Nat → Int) (L : Nat) (_c0 : C 0 % 2 = 1)
    (cl : ∀ i > L, C i % 2 = 0) (odd : ∀ i, i%2=1 → C i%2=0)
    (k : Nat) (hk : L < k) (ho : k%2=1) :
    ∀ i, 0 < i → i ≤ k*k → (C i * (sigma (k*k-i) : Int))%2 = 0 := by
  intro i hi _hle
  rw [Int.mul_emod]
  by_cases big : L < i
  · rw [cl _ big]; simp
  by_cases oi : i%2 = 1
  · rw [odd _ oi]; simp
  have hz := sigma_gap k i ho hi (by omega) (by omega)
  have hzi : (sigma (k*k-i) : Int) % 2 = 0 := by omega
  rw [hzi]; simp

theorem isolated_term (C : Nat → Int) (c0 : C 0 % 2 = 1)
    (k : Nat) (ho : k%2=1) :
    (C 0 * (sigma (k*k-0) : Int)) % 2 = 1 := by
  have h := sigma_square k ho
  have hi : (sigma (k*k) : Int)%2 = 1 := by omega
  rw [Nat.sub_zero,Int.mul_emod,c0,hi]
  decide

end PartitionFilter
