import Prediction.ParityRate
import Prediction.TranslateWeight

namespace PartitionFilter
open Ordinary LogD

def countOdd (js : List Nat) (n : Nat) :=
  errors 1 0 (output (0::js)) (fun _ => 0) n

/-- A uniform fourth-root lower bound, in exact arithmetic.
    Neither the lag list nor its largest lag is fixed in advance. -/
theorem odd_lower :
    ∃ K : Nat, ∀ (js : List Nat), (∀ j ∈ js, 0 < j) →
      ∀ t n : Nat, 4*t^2 < n →
        t ≤ K*(countOdd js n * (js.length+1))^2 := by
  obtain ⟨K,h⟩ := power_law
  refine ⟨K,?_⟩
  intro js hp t n hn
  by_cases z : t=0
  · omega
  let f : Series := fun i => (delayed i (0::js) : Int)
  have e : f 0 = 1 := by
    have w := Conv.frequency_zero js 0 hp
    exact w
  let b := 2*t*(2*t)
  have eq : b=4*t^2 := by
    unfold b
    rw [Nat.pow_two,show 4=2*2 by decide]
    ac_rfl
  have a : wt b f ≤ countOdd js n := by
    unfold wt f
    rw [weight_output]
    exact mono _ _ _ _ (by omega)
  have c : wt b (euler b f) ≤ js.length+1 := weight_euler b (0::js)
  exact Nat.le_trans (h t (by omega) f e)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul a c) 2))

/-- The target may itself be any periodic function (modulo two). -/
theorem periodic_lower :
    ∃ K : Nat, ∀ (js : List Nat), (∀ j ∈ js, 0 < j) →
      ∀ (T : Nat) (g : Nat → Nat), 0 < T → (∀ i, g (i+T)%2 = g i%2) →
      ∀ t n : Nat, 4*t^2 < n →
        t ≤ K*((T + 2*errors 1 0 (output (0::js)) g n) * (2*(js.length+1)))^2 := by
  obtain ⟨K,h⟩ := odd_lower
  refine ⟨K,?_⟩
  intro js hp T g ht hg t n hn
  let ls := js ++ (0::js).map (fun j => j+T)
  have ok : ∀ j ∈ ls, 0 < j := by
    intro j hj
    rcases List.mem_append.mp hj with h1|h1
    · exact hp _ h1
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h1
      omega
  have c := h ls ok t n hn
  have d : ls.length+1 = 2*(js.length+1) := by
    simp only [ls,List.length_append,List.length_map,List.length_cons]
    omega
  rw [d] at c
  exact Nat.le_trans c (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (filter_loss 1 0 T n (0::js) g (Nat.one_dvd _) hg)) 2))

/-- Both possible affine constants, without any asymptotic notation or assumptions. -/
theorem affine_lower :
    ∃ K : Nat, ∀ (js : List Nat), (∀ j ∈ js, 0 < j) →
      ∀ c t n : Nat, 4*t^2 < n →
        t ≤ K*((1+2*errors 1 0 (output (0::js)) (fun _ => c) n)*(js.length+1))^2 := by
  obtain ⟨K,h⟩ := periodic_lower
  refine ⟨K*4,?_⟩
  intro js hp c t n hn
  have w := h js hp 1 (fun _ => c) (by decide) (fun _ => rfl) t n hn
  rw [Nat.mul_left_comm _ 2, Nat.mul_pow 2,← Nat.mul_assoc] at w
  exact w

/-- A literal divergence statement, simultaneous over all lag choices and constants. -/
theorem arbitrary_errors (s m : Nat) :
    ∃ N, ∀ n ≥ N, ∀ (js : List Nat), js.length ≤ s → (∀ j ∈ js, 0 < j) →
      ∀ c : Nat, m ≤ errors 1 0 (output (0::js)) (fun _ => c) n := by
  obtain ⟨K,h⟩ := affine_lower
  let t := K*((1+2*m)*(s+1))^2+1
  refine ⟨4*t^2+1,?_⟩
  intro n hn js le hp c
  apply Nat.le_of_not_lt
  intro bad
  have a := h js hp c t n (by omega)
  have b := Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.le_of_lt bad)) 1)
    (Nat.add_le_add_right le 1)
  have v := Nat.le_trans a (Nat.mul_le_mul_left K (Nat.pow_le_pow_left b 2))
  exact Nat.not_succ_le_self _ v

/-- No exact affine predictor with memory M can work on the entire
    post-initialization segment of a prefix longer than (4*M+5)^2. -/
theorem memory_bound (js : List Nat) (M n c : Nat)
    (hp : ∀ j ∈ js, 0 < j) (hm : ∀ j ∈ js, j ≤ M)
    (correct : ∀ i, M ≤ i → i < n → delayed i (0::js)%2 = c%2) :
    n ≤ (4*M+5)^2 := by
  obtain ⟨i,lo,hi,h⟩ := LogD.mistake js M M 1 (fun _ => c) hp hm
    (by decide) (fun _ => rfl)
  unfold LogD.horizon at hi
  rw [show 2*(M+M+2*1)+1=4*M+5 by omega] at hi
  exact Nat.le_of_not_lt (fun hn => h (correct i (by omega) (by omega)))

/-- The same uniform divergence after deleting any prescribed initial segment. -/
theorem trimmed (s L m : Nat) :
    ∃ N, ∀ n ≥ N, ∀ (js : List Nat), js.length ≤ s → (∀ j ∈ js, 0 < j) →
    ∀ c : Nat, m ≤ errors 1 0 (output (0::js)) (fun _ => c) n -
      errors 1 0 (output (0::js)) (fun _ => c) L := by
  obtain ⟨N,h⟩ := arbitrary_errors s (m+L)
  refine ⟨N,?_⟩
  intro n hn js le hp c
  have w := h n hn js le hp c
  have ub (i : Nat) : errors 1 0 (output (0::js)) (fun _ => c) i ≤ i := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => rw [errors]; split <;> omega
  have := ub L
  omega

end PartitionFilter
