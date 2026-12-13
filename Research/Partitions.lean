import Research.PartitionData

namespace Partitions
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => f k && every f k

theorem get {f : Nat → Bool} {n i : Nat} (h : every f n = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

-- Euler's recurrence. The first omitted index is 31, with 31·92/2 > 1279.
def terms (back : Nat → Nat) (parity : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    terms back parity k + if (k+1)%2 == parity then
      back ((k+1)*(3*(k+1)-1)/2) + back ((k+1)*(3*(k+1)+1)/2)
    else 0

def step (p : Nat → Nat) (n : Nat) : Nat :=
  let back := fun d => if 0 < d ∧ d ≤ n then p (n-d) else 0
  if n == 0 then 1 else terms back 1 30 - terms back 0 30

def EulerPrefix (p : Nat → Nat) := ∀ n < 1280, p n = step p n

def test (p : Nat → Nat) (m r : Nat) :=
  every (fun k => p (m*k+r) % m == 0) 5

def row (m : Nat) := every (fun r => !(test tab m r) || hits.contains (m,r)) m


def interval (f : Nat → Bool) (a b : Nat) :=
  every (fun i => f (a+i)) (b-a) = true

theorem join {f : Nat → Bool} {a b c : Nat} (l : interval f a b) (r : interval f b c) :
    interval f a c := by
  have h : ∀ i < c-a, f (a+i) = true := by
    intro i hi
    by_cases e : a+i < b
    · exact get l (i := i) (by omega)
    · have t := get r (i := a+i-b) (by omega)
      simpa only [show b+(a+i-b) = a+i by omega] using t
  unfold interval
  generalize c-a = n at *
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [every, Bool.and_eq_true]
    exact ⟨h n (by omega), ih (fun i hi => h i (by omega))⟩

def ec (n : Nat) := tab n == step tab n
def rc (i : Nat) := row (i+2)
set_option Elab.async false
theorem ec0 : interval ec 0 32 := by unfold interval; decide +kernel
theorem ec32 : interval ec 32 64 := by unfold interval; decide +kernel
theorem ec64 : interval ec 64 96 := by unfold interval; decide +kernel
theorem ec96 : interval ec 96 128 := by unfold interval; decide +kernel
theorem ec128 : interval ec 128 160 := by unfold interval; decide +kernel
theorem ec160 : interval ec 160 192 := by unfold interval; decide +kernel
theorem ec192 : interval ec 192 224 := by unfold interval; decide +kernel
theorem ec224 : interval ec 224 256 := by unfold interval; decide +kernel
theorem ec256 : interval ec 256 288 := by unfold interval; decide +kernel
theorem ec288 : interval ec 288 320 := by unfold interval; decide +kernel
theorem ec320 : interval ec 320 352 := by unfold interval; decide +kernel
theorem ec352 : interval ec 352 384 := by unfold interval; decide +kernel
theorem ec384 : interval ec 384 416 := by unfold interval; decide +kernel
theorem ec416 : interval ec 416 448 := by unfold interval; decide +kernel
theorem ec448 : interval ec 448 480 := by unfold interval; decide +kernel
theorem ec480 : interval ec 480 512 := by unfold interval; decide +kernel
theorem ec512 : interval ec 512 544 := by unfold interval; decide +kernel
theorem ec544 : interval ec 544 576 := by unfold interval; decide +kernel
theorem ec576 : interval ec 576 608 := by unfold interval; decide +kernel
theorem ec608 : interval ec 608 640 := by unfold interval; decide +kernel
theorem ec640 : interval ec 640 672 := by unfold interval; decide +kernel
theorem ec672 : interval ec 672 704 := by unfold interval; decide +kernel
theorem ec704 : interval ec 704 736 := by unfold interval; decide +kernel
theorem ec736 : interval ec 736 768 := by unfold interval; decide +kernel
theorem ec768 : interval ec 768 800 := by unfold interval; decide +kernel
theorem ec800 : interval ec 800 832 := by unfold interval; decide +kernel
theorem ec832 : interval ec 832 864 := by unfold interval; decide +kernel
theorem ec864 : interval ec 864 896 := by unfold interval; decide +kernel
theorem ec896 : interval ec 896 928 := by unfold interval; decide +kernel
theorem ec928 : interval ec 928 960 := by unfold interval; decide +kernel
theorem ec960 : interval ec 960 992 := by unfold interval; decide +kernel
theorem ec992 : interval ec 992 1024 := by unfold interval; decide +kernel
theorem ec1024 : interval ec 1024 1056 := by unfold interval; decide +kernel
theorem ec1056 : interval ec 1056 1088 := by unfold interval; decide +kernel
theorem ec1088 : interval ec 1088 1120 := by unfold interval; decide +kernel
theorem ec1120 : interval ec 1120 1152 := by unfold interval; decide +kernel
theorem ec1152 : interval ec 1152 1184 := by unfold interval; decide +kernel
theorem ec1184 : interval ec 1184 1216 := by unfold interval; decide +kernel
theorem ec1216 : interval ec 1216 1248 := by unfold interval; decide +kernel
theorem ec1248 : interval ec 1248 1280 := by unfold interval; decide +kernel
theorem ecAll : interval ec 0 1280 :=
  (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join ec0 ec32) ec64) ec96) ec128) ec160) ec192) ec224) ec256) ec288) ec320) ec352) ec384) ec416) ec448) ec480) ec512) ec544) ec576) ec608) ec640) ec672) ec704) ec736) ec768) ec800) ec832) ec864) ec896) ec928) ec960) ec992) ec1024) ec1056) ec1088) ec1120) ec1152) ec1184) ec1216) ec1248)
theorem rc0 : interval rc 0 10 := by unfold interval; decide +kernel
theorem rc10 : interval rc 10 20 := by unfold interval; decide +kernel
theorem rc20 : interval rc 20 30 := by unfold interval; decide +kernel
theorem rc30 : interval rc 30 40 := by unfold interval; decide +kernel
theorem rc40 : interval rc 40 50 := by unfold interval; decide +kernel
theorem rc50 : interval rc 50 60 := by unfold interval; decide +kernel
theorem rc60 : interval rc 60 70 := by unfold interval; decide +kernel
theorem rc70 : interval rc 70 80 := by unfold interval; decide +kernel
theorem rc80 : interval rc 80 90 := by unfold interval; decide +kernel
theorem rc90 : interval rc 90 100 := by unfold interval; decide +kernel
theorem rc100 : interval rc 100 110 := by unfold interval; decide +kernel
theorem rc110 : interval rc 110 120 := by unfold interval; decide +kernel
theorem rc120 : interval rc 120 130 := by unfold interval; decide +kernel
theorem rc130 : interval rc 130 140 := by unfold interval; decide +kernel
theorem rc140 : interval rc 140 150 := by unfold interval; decide +kernel
theorem rc150 : interval rc 150 160 := by unfold interval; decide +kernel
theorem rc160 : interval rc 160 170 := by unfold interval; decide +kernel
theorem rc170 : interval rc 170 180 := by unfold interval; decide +kernel
theorem rc180 : interval rc 180 190 := by unfold interval; decide +kernel
theorem rc190 : interval rc 190 200 := by unfold interval; decide +kernel
theorem rc200 : interval rc 200 210 := by unfold interval; decide +kernel
theorem rc210 : interval rc 210 220 := by unfold interval; decide +kernel
theorem rc220 : interval rc 220 230 := by unfold interval; decide +kernel
theorem rc230 : interval rc 230 240 := by unfold interval; decide +kernel
theorem rc240 : interval rc 240 250 := by unfold interval; decide +kernel
theorem rc250 : interval rc 250 255 := by unfold interval; decide +kernel
theorem rcAll : interval rc 0 255 :=
  (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join rc0 rc10) rc20) rc30) rc40) rc50) rc60) rc70) rc80) rc90) rc100) rc110) rc120) rc130) rc140) rc150) rc160) rc170) rc180) rc190) rc200) rc210) rc220) rc230) rc240) rc250)
end Partitions
