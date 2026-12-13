import Std

namespace PartitionFilter

def divisors (n : Nat) := (List.range (n+1)).filter (fun d => decide (d ∣ n))

private theorem mem (n : Nat) (hn : 0 < n) (d : Nat) :
    d ∈ divisors n ↔ d ∣ n := by
  simp only [divisors,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn h),h⟩⟩

private theorem card_bound (l r : List Nat) (hl : l.Nodup) (h : ∀ x ∈ l, x ∈ r) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp hl
    have hm := h x (by simp)
    have t := ih (r.erase x) hd (by
      intro i hi
      apply (List.mem_erase_of_ne (by intro e; subst i; exact hx hi)).mpr
      exact h i (List.mem_cons_of_mem _ hi))
    rw [List.length_erase_of_mem hm] at t
    have := List.length_pos_of_mem hm
    rw [List.length_cons]; omega

private theorem least (n : Nat) (hn : 1 < n) :
    ∃ p, 1 < p ∧ p ∣ n ∧ ∀ d, 1 < d → d ∣ n → p ≤ d := by
  suffices ∀ m, 1 < m → m ∣ n → ∃ p, 1 < p ∧ p ∣ n ∧ ∀ d, 1 < d → d ∣ n → p ≤ d from
    this n hn (Nat.dvd_refl _)
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hd
    by_cases e : ∃ d, 1 < d ∧ d ∣ n ∧ d < m
    · obtain ⟨d,hd',dn,dm⟩ := e
      exact ih d dm hd' dn
    · exact ⟨m,hm,hd,fun d h1 h2 => Nat.le_of_not_lt (fun lt => e ⟨d,h1,h2,lt⟩)⟩

private theorem strip_all (p : Nat) (hp : 1 < p) (n : Nat) (hn : 0 < n) :
    ∃ a m, 0 < m ∧ ¬ p ∣ m ∧ n = p^a*m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : p ∣ n
    · have eq := Nat.mul_div_cancel' h
      have pos : 0 < n / p := by
        by_cases e : n/p=0
        · rw [e,Nat.mul_zero] at eq; omega
        · exact Nat.pos_of_ne_zero e
      obtain ⟨a,m,hm,hd,he⟩ := ih _ (Nat.div_lt_self hn hp) pos
      refine ⟨a+1,m,hm,hd,?_⟩
      rw [Nat.pow_succ,Nat.mul_comm (p^a),Nat.mul_assoc,← he,eq]
    · exact ⟨0,n,hn,h,by simp⟩

private theorem power_factor (p a d : Nat) (pr : ∀ x, x ∣ p → x=1 ∨ x=p)
    (hd : d ∣ p^a) : ∃ k ≤ a, d=p^k := by
  induction a generalizing d with
  | zero =>
    rw [Nat.pow_zero] at hd
    exact ⟨0, Nat.le_refl _, Nat.eq_one_of_dvd_one hd⟩
  | succ a ih =>
    rw [Nat.pow_succ,Nat.dvd_mul] at hd
    obtain ⟨u,v,hu,hv,rfl⟩ := hd
    obtain ⟨k,hk,ek⟩ := ih u hu
    rcases pr v hv with rfl|rfl
    · exact ⟨k,by omega,by rw [Nat.mul_one,ek]⟩
    · exact ⟨k+1,by omega,by rw [Nat.pow_succ,ek]⟩

private theorem divisor_step (p a m : Nat) (hp : 0 < p) (hm : 0 < m)
    (pr : ∀ x, x ∣ p → x=1 ∨ x=p) :
    (divisors (p^a*m)).length ≤ (a+1)*(divisors m).length := by
  let f := fun i : Nat => (divisors m).map (fun v => p^i*v)
  have len (xs : List Nat) : (xs.flatMap f).length = xs.length*(divisors m).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
      simp [f]
  have bounds := card_bound (divisors (p^a*m)) ((List.range (a+1)).flatMap f)
    (List.nodup_range.sublist List.filter_sublist) (by
      intro x hx
      obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp ((mem _ (Nat.mul_pos (Nat.pow_pos hp) hm) _).mp hx)
      obtain ⟨k,hk,rfl⟩ := power_factor p a u pr hu
      exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),
          List.mem_map.mpr ⟨v,(mem _ hm _).mpr hv,rfl⟩⟩)
  rwa [len,List.length_range] at bounds

private theorem exp_bound (r : Nat) (hr : 0 < r) (p a : Nat) (hp : 1 < p) :
    (a+1)^r ≤ (r^r)^(if p < (2^r) then 1 else 0)*p^a := by
  by_cases h : p < (2^r)
  · rw [if_pos h,Nat.pow_one]
    have t : a+1 ≤ r*2^(a/r) := by
      have ht : a/r < 2^(a/r) := Nat.lt_two_pow_self
      have := Nat.div_add_mod a r
      have := Nat.mul_le_mul_left r ht
      rw [Nat.mul_succ] at this
      have := Nat.mod_lt a hr
      omega
    have le := Nat.pow_le_pow_left t r
    rw [Nat.mul_pow,← Nat.pow_mul] at le
    exact Nat.le_trans le (Nat.mul_le_mul_left (r^r)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (show a/r*r ≤ a from Nat.div_mul_le_self a r))
                    (Nat.pow_le_pow_left hp a)))
  · rw [if_neg h,Nat.pow_zero,Nat.one_mul]
    have le := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := a)) r
    rw [← Nat.pow_mul,Nat.mul_comm a r,Nat.pow_mul] at le
    exact Nat.le_trans le (Nat.pow_le_pow_left (Nat.le_of_not_lt h) _)

private theorem main_bound (r : Nat) (hr : 0 < r) (n : Nat) (hn : 0 < n) (k : Nat)
    (hk : ∀ d, 1 < d → d ∣ n → k ≤ d) :
    (divisors n).length ^ r ≤ (r^r)^((2^r)-k)*n := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    by_cases one : n=1
    · subst n
      rw [Nat.mul_one,show (divisors 1).length = 1 by decide,Nat.one_pow]
      exact Nat.pow_pos (Nat.pow_pos hr)
    obtain ⟨p,hp,hd,small⟩ := least n (by omega)
    have pr (x : Nat) (hx : x ∣ p) : x=1 ∨ x=p := by
      have xp := Nat.pos_of_dvd_of_pos hx (by omega : 0<p)
      have up := Nat.le_of_dvd (by omega : 0<p) hx
      by_cases he : x=1
      · exact Or.inl he
      · exact Or.inr (Nat.le_antisymm up (small x (by omega) (Nat.dvd_trans hx hd)))
    obtain ⟨a,m,hm,nd,eq⟩ := strip_all p hp n hn
    have md : m ∣ n := ⟨p^a,eq.trans (Nat.mul_comm _ _)⟩
    have lt : m < n := by
      have := Nat.le_of_dvd hn md
      have ne : m ≠ n := fun e => nd (e.symm ▸ hd)
      omega
    have im := ih m lt hm (p+1) (by
      intro d hd' dm
      have := small d hd' (Nat.dvd_trans dm md)
      have ne : p ≠ d := fun e => nd (e.symm ▸ dm)
      omega)
    have pk := hk p hp hd
    have hpow := Nat.pow_le_pow_right (Nat.pow_pos hr : 0 < (r^r))
       (show (if p < (2^r) then 1 else 0) + ((2^r)-(p+1)) ≤ (2^r)-k by split <;> omega)
    rw [eq]
    have ds := Nat.pow_le_pow_left (divisor_step p a m (by omega) hm pr) r
    rw [Nat.mul_pow] at ds
    apply Nat.le_trans ds
    apply Nat.le_trans (Nat.mul_le_mul (exp_bound r hr p a hp) im)
    rw [Nat.mul_mul_mul_comm,← Nat.pow_add]
    exact Nat.mul_le_mul_right _ hpow

theorem divisor_power (r : Nat) (hr : 0 < r) :
    ∃ C : Nat, ∀ n : Nat, 0<n → (divisors n).length ^ r ≤ C*n :=
  ⟨(r^r)^(2^r-2),fun n hn => main_bound r hr n hn 2 (fun _ h _ => h)⟩

theorem divisor_bound : ∃ C : Nat, ∀ n : Nat, 0<n → (divisors n).length ^ 4 ≤ C*n :=
  ⟨256^14,fun n hn => main_bound 4 (by decide) n hn 2 (fun _ h _ => h)⟩

end PartitionFilter
