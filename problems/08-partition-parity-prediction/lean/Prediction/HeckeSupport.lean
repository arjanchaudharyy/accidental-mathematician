import Cutoff.Prime

namespace HeckeSupport
open DelayProof

abbrev Coeff := Nat → Bool
def oddPrime (p : Nat) := Prime p ∧ p%2=1

/-- Reduction of an odd-prime Hecke operator on level-one coefficients. -/
def T (p : Nat) (f : Coeff) : Coeff :=
  fun n => f (p*n) ^^ (if p ∣ n then f (n/p) else false)

/-- Every chain of k odd-prime operators kills f. -/
def Killed : Nat → Coeff → Prop
  | 0, f => ∀ n, f n = false
  | k+1, f => ∀ p, oddPrime p → Killed k (T p f)

def prod : List Nat → Nat
  | [] => 1
  | p::ps => p * prod ps

def Factors (ps : List Nat) :=
  ps.Nodup ∧ ∀ p ∈ ps, oddPrime p

private theorem mul_out {p u v : Nat} (hp : Prime p) (hu : ¬p ∣ u) (hv : ¬p ∣ v) :
    ¬p ∣ u*v := by
  intro w
  have a : Nat.gcd p u = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_left p u) with h | h
    · exact h
    · exact False.elim (hu (h ▸ Nat.gcd_dvd_right p u))
  rw [← Nat.dvd_gcd_mul_iff_dvd_mul,a,Nat.one_mul] at w
  exact hv w

private theorem prod_out (p : Nat) (hp : Prime p) (ps : List Nat)
    (h : Factors ps) (notin : p ∉ ps) : ¬p ∣ prod ps := by
  induction ps with
  | nil =>
    intro z
    rw [prod] at z
    have := Nat.eq_one_of_dvd_one z
    have := hp.1
    omega
  | cons q qs ih =>
    simp only [List.mem_cons,not_or] at notin
    rw [prod]
    apply mul_out hp
    · intro pq
      rcases (h.2 q (by simp)).1.2 _ pq with u | u
      · have := hp.1; omega
      · exact notin.1 u
    · exact ih ⟨(List.nodup_cons.mp h.1).2,fun t ht => h.2 t (List.mem_cons_of_mem _ ht)⟩ notin.2

private theorem one_step {p m : Nat} (hp : Prime p) (hm : ¬p ∣ m)
    (f : Coeff) (v : Nat) (vpos : 0 < v) (h : f (v^2*(p*m)) = true) :
    ∃ w, 0 < w ∧ T p f (w^2*m) = true := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    have pp := hp.1
    by_cases hv : p ∣ v
    · obtain ⟨u,hu⟩ := hv
      have ult : u < v := by
        have := Nat.mul_le_mul_right u pp
        omega
      have he : v^2*m = p*(u^2*(p*m)) := by
        rw [hu,Nat.mul_pow,Nat.pow_two p]
        ac_rfl
      by_cases hu' : f (u^2*(p*m)) = true
      · exact ih _ ult (by cases u <;> simp_all) hu'
      refine ⟨v,vpos,?_⟩
      unfold T
      rw [show p*(v^2*m)=v^2*(p*m) by ac_rfl,h,he,if_pos (Nat.dvd_mul_right _ _),
          Nat.mul_div_cancel_left _ (by omega)]
      simp [hu']
    · refine ⟨v,vpos,?_⟩
      have no := mul_out hp (show ¬p ∣ v^2 by rw [Nat.pow_two]; exact mul_out hp hv hv) hm
      unfold T
      rw [if_neg no,show p*(v^2*m)=v^2*(p*m) by ac_rfl,h]
      rfl

private theorem prime_div (n : Nat) (h : n ≥ 2) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases ok : Prime n
    · exact ⟨n,ok,Nat.dvd_refl _⟩
    apply Classical.byContradiction
    intro no
    apply ok
    refine ⟨h,fun d hd => ?_⟩
    have le := Nat.le_of_dvd (show 0 < n by omega) hd
    have dn : d ≠ 0 := by intro e; simp [e] at hd; omega
    by_cases small : d < n ∧ 2 ≤ d
    · obtain ⟨p,hp,w⟩ := ih _ small.1 small.2
      exact False.elim (no ⟨p,hp,Nat.dvd_trans w hd⟩)
    · omega

private theorem remove (p : Nat) (ps : List Nat) (h : Factors ps) (mem : p ∈ ps) :
    ∃ qs, Factors qs ∧ p ∉ qs ∧ prod ps = p * prod qs ∧ ∀ q ∈ qs, q ∈ ps := by
  induction ps with
  | nil => simp at mem
  | cons q qs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h.1
    have tail : Factors qs := ⟨hd,fun t ht => h.2 t (List.mem_cons_of_mem _ ht)⟩
    rcases List.mem_cons.mp mem with e|e
    · subst q
      exact ⟨qs,tail,hn,rfl,fun _ h' => List.mem_cons_of_mem _ h'⟩
    · obtain ⟨xs,hx,ne,eq,sub⟩ := ih tail e
      have sub' : ∀ t ∈ q::xs, t ∈ q::qs := by
        intro t ht
        rcases List.mem_cons.mp ht with a|a
        · exact List.mem_cons.mpr (Or.inl a)
        · exact List.mem_cons_of_mem _ (sub _ a)
      refine ⟨q::xs,⟨List.nodup_cons.mpr ⟨fun hx' => hn (sub _ hx'),hx.1⟩,
        fun t ht => h.2 t (sub' _ ht)⟩,?_,?_,sub'⟩
      · intro w
        rcases List.mem_cons.mp w with b|b
        · subst p; exact hn e
        · exact ne b
      · rw [prod,prod,eq,Nat.mul_left_comm q p]

/-- An odd integer decomposes into a square times distinct odd primes. -/
theorem split_odd (n : Nat) (hn : n%2=1) :
    ∃ v ps, 0 < v ∧ Factors ps ∧ n = v^2 * prod ps := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n=1
    · exact ⟨1,[],by decide,⟨by simp,by simp⟩,small⟩
    obtain ⟨p,hp,m,e⟩ := prime_div n (by omega)
    have pm := hp.1
    have po : p%2=1 ∧ m%2=1 := by
      rw [e,Nat.mul_mod] at hn
      rcases Nat.mod_two_eq_zero_or_one p with a|a <;>
        rcases Nat.mod_two_eq_zero_or_one m with b|b <;> rw [a,b] at hn
      all_goals first | exact ⟨a,b⟩ | exact False.elim (by revert hn; decide)
    have lt : m < n := by have := Nat.mul_le_mul_right m pm; omega
    obtain ⟨v,ps,hv,hps,em⟩ := ih m lt po.2
    by_cases mem : p ∈ ps
    · obtain ⟨qs,hqs,_,w,_⟩ := remove p ps hps mem
      refine ⟨p*v,qs,Nat.mul_pos (by omega) hv,hqs,?_⟩
      rw [e,em,w,Nat.mul_pow,Nat.pow_two p]; ac_rfl
    · refine ⟨v,p::ps,hv,⟨List.nodup_cons.mpr ⟨mem,hps.1⟩,?_⟩,?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with eq|eq
        · subst q; exact ⟨hp,po.1⟩
        · exact hps.2 q eq
      · rw [e,em,prod,Nat.mul_left_comm]

theorem length_bound {k v : Nat} {f : Coeff} {ps : List Nat}
    (h : Killed k f) (hv : 0 < v) (hp : Factors ps) (a : f (v^2*prod ps) = true) :
    ps.length < k := by
  induction k generalizing f ps v with
  | zero =>
    rw [Killed] at h
    rw [h] at a
    contradiction
  | succ k ih =>
    cases ps with
    | nil => simp
    | cons p ps =>
      have prime := hp.2 p (by simp)
      obtain ⟨ne,nd⟩ := List.nodup_cons.mp hp.1
      have rest : Factors ps := ⟨nd,fun q hq => hp.2 q (List.mem_cons_of_mem _ hq)⟩
      obtain ⟨w,hw,hw'⟩ := one_step prime.1 (prod_out p prime.1 ps rest ne) f v hv a
      rw [Killed] at h
      exact Nat.succ_lt_succ (ih (h p prime) hw rest hw')

/-- The support conclusion from nilpotence, with no factorization hypothesis. -/
theorem sparse_support {r n : Nat} {f : Coeff}
    (h : Killed (r+1) f) (hn : n%2=1) (a : f n = true) :
    ∃ v ps, 0 < v ∧ Factors ps ∧ n = v^2 * prod ps ∧ ps.length ≤ r := by
  obtain ⟨v,ps,hv,hps,eq⟩ := split_odd n hn
  rw [eq] at a
  exact ⟨v,ps,hv,hps,eq,Nat.le_of_lt_succ (length_bound h hv hps a)⟩

/-- Compose Hecke operators from left to right in list order. -/
def chain : List Nat → Coeff → Coeff
  | [], f => f
  | p::ps, f => chain ps (T p f)

theorem squarefree_coeff {ps : List Nat} (valid : Factors ps) (f : Coeff) :
    chain ps f 1 = f (prod ps) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp valid.1
    have hp := valid.2 p (by simp)
    have tail : Factors ps := ⟨nd,fun q hq => valid.2 q (List.mem_cons_of_mem _ hq)⟩
    rw [chain,ih tail,prod]
    unfold T
    simp [prod_out p hp.1 ps tail ne]

def plus (f g : Coeff) : Coeff := fun n => f n ^^ g n

private theorem distributes (p : Nat) (f g : Coeff) :
    T p (plus f g) = plus (T p f) (T p g) := by
  funext n
  simp only [T,plus]
  split <;> cases f (p*n) <;> cases g (p*n) <;> cases f (n/p) <;>
    cases g (n/p) <;> rfl

theorem killed_equal {k : Nat} {ps : List Nat} {f g : Coeff}
    (kill : Killed k (plus f g)) (len : ps.length=k) (valid : ∀ p ∈ ps, oddPrime p) :
    chain ps f = chain ps g := by
  induction ps generalizing k f g with
  | nil =>
    subst k
    rw [List.length_nil,Killed] at kill
    funext n
    specialize kill n
    unfold plus at kill
    rw [chain,chain]
    cases h : f n <;> cases i : g n <;> simp_all
  | cons p ps ih =>
    subst k
    rw [List.length_cons,Killed] at kill
    specialize kill p (valid p (by simp))
    rw [distributes] at kill
    exact ih kill rfl (fun q hq => valid q (List.mem_cons_of_mem _ hq))

/-- A leading operator agreement only along the T₅ tower is sufficient.
At step k+1 there are k operators left to kill the correction. -/
def Tower : Nat → Coeff → Prop
  | 0, f => f 1 = true
  | k+1, f =>
      Tower k (T 5 f) ∧
      ∀ p, oddPrime p → p%8=5 → Killed k (plus (T p f) (T 5 f))

theorem tower_hit {k : Nat} {ps : List Nat} {f : Coeff}
    (h : Tower k f) (len : ps.length=k) (valid : ∀ p ∈ ps, oddPrime p ∧ p%8=5) :
    chain ps f 1 = true := by
  induction ps generalizing k f with
  | nil => subst k; exact h
  | cons p ps ih =>
    subst k
    rw [List.length_cons,Tower] at h
    have hp := valid p (by simp)
    have ht : ∀ q ∈ ps, oddPrime q ∧ q%8=5 :=
      fun q hq => valid q (List.mem_cons_of_mem _ hq)
    rw [chain,killed_equal (h.2 p hp.1 hp.2) rfl (fun q hq => (ht q hq).1)]
    exact ih h.1 rfl ht

/-- Squarefree seed conclusion from the stated tower obligations. -/
theorem seed {r : Nat} {f : Coeff} {ps : List Nat}
    (h : Tower r f) (len : ps.length=r) (valid : Factors ps)
    (classes : ∀ p ∈ ps, p%8=5) :
    f (prod ps) = true := by
  rw [← squarefree_coeff valid f]
  exact tower_hit h len (fun p hp => ⟨valid.2 p hp,classes p hp⟩)

private theorem div_iff {p q : Nat} (hp : Prime p) (hne : ¬p∣q) (n : Nat) :
    p ∣ q*n ↔ p ∣ n :=
  ⟨fun d => Classical.byContradiction (fun h => mul_out hp hne h d),
    fun h => Nat.dvd_trans h (Nat.dvd_mul_left _ _)⟩

private theorem swap1 (p q n : Nat) (hq : Prime q)
    (qp : ¬q ∣ p) (f : Coeff) :
    T p (T q f) n =
    ((f (q*(p*n)) ^^ (if q ∣ n then f (p*(n/q)) else false)) ^^
    ((if p ∣ n then f (q*(n/p)) else false) ^^
    (if p ∣ n ∧ q ∣ n then f (n/(p*q)) else false))) := by
  simp only [T,div_iff hq qp]
  have e : q ∣ n → (p*n)/q = p*(n/q) := by
    rintro ⟨x,rfl⟩
    rw [Nat.mul_left_comm,Nat.mul_div_cancel_left _ (show 0 < q from Nat.lt_of_lt_of_le (by decide) hq.1),
      Nat.mul_div_cancel_left _ (show 0 < q from Nat.lt_of_lt_of_le (by decide) hq.1)]
  by_cases dn : p ∣ n
  · have t : q ∣ n/p ↔ q ∣ n := by
      conv => rhs; rw [← Nat.mul_div_cancel' dn]
      exact (div_iff hq qp _).symm
    by_cases qn : q ∣ n
    · simp [dn,qn,t,e qn,Nat.div_div_eq_div_mul]
    · simp [dn,qn,t]
  · by_cases qn : q ∣ n
    · simp [dn,qn,e qn]
    · simp [dn,qn]

theorem commute {p q : Nat} (hp : Prime p) (hq : Prime q) (f : Coeff) :
    T p (T q f) = T q (T p f) := by
  by_cases he : p=q
  · rw [he]
  have pq : ¬p∣q := by intro h; have := hq.2 _ h; have := hp.1; omega
  have qp : ¬q∣p := by intro h; have := hp.2 _ h; have := hq.1; omega
  funext n
  rw [swap1 _ _ _ hq qp,swap1 _ _ _ hp pq,
      Nat.mul_left_comm q p n,Nat.mul_comm q p]
  simp only [and_comm]
  have swap (x y z w : Bool) : ((x ^^ y) ^^ (z ^^ w)) = ((x ^^ z) ^^ (y ^^ w)) := by
    cases x <;> cases y <;> cases z <;> cases w <;> rfl
  exact swap _ _ _ _

def five : Nat → Coeff → Coeff
  | 0, f => f
  | k+1, f => five k (T 5 f)

private theorem five_prime : oddPrime 5 := by
  refine ⟨⟨by decide,?_⟩,by decide⟩
  intro d hd
  have h := Nat.le_of_dvd (by decide : 0<5) hd
  have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
  rcases this with e|e|e|e|e|e <;> subst d <;> first | decide | contradiction

theorem tower_of_correction {k : Nat} {f : Coeff} (a : five k f 1 = true)
    (corr : ∀ p, oddPrime p → p%8=5 → Killed (k-1) (plus (T p f) (T 5 f))) :
    Tower k f := by
  induction k generalizing f with
  | zero => exact a
  | succ k ih =>
    rw [Tower]
    refine ⟨ih a ?_,corr⟩
    intro p hp hp5
    have h := corr p hp hp5
    rw [commute hp.1 five_prime.1,← distributes]
    cases k with
    | zero =>
      intro n
      rw [show plus (T p f) (T 5 f) = (fun _ => false) from funext h]
      simp [T]
    | succ k => exact h 5 five_prime

/-- Finite F₂ linear combinations of operator words of length at least two. -/
inductive Quadratic (f : Coeff) : Coeff → Prop where
  | zero : Quadratic f (fun _ => false)
  | term (ps : List Nat) (len : 2 ≤ ps.length) (hp : ∀ p ∈ ps, oddPrime p) :
      Quadratic f (chain ps f)
  | sum {u v : Coeff} : Quadratic f u → Quadratic f v → Quadratic f (plus u v)

private theorem killed_sum {k : Nat} {f g : Coeff} (a : Killed k f) (b : Killed k g) :
    Killed k (plus f g) := by
  induction k generalizing f g with
  | zero => intro n; unfold plus; rw [a n,b n]; rfl
  | succ k ih =>
    intro p hp
    rw [distributes]
    exact ih (a p hp) (b p hp)

private theorem killed_zero (k : Nat) : Killed k (fun _ => false) := by
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    intro p _
    rw [show T p (fun _ => false) = (fun _ => false) by funext n; simp [T]]
    exact ih

private theorem killed_word {f : Coeff} {m k : Nat} {ps : List Nat}
    (h : Killed m f) (le : m ≤ ps.length + k) (hp : ∀ p ∈ ps, oddPrime p) :
    Killed k (chain ps f) := by
  induction ps generalizing f m with
  | nil =>
    induction k generalizing m f with
    | zero => rw [show m=0 by simp at le; omega] at h; exact h
    | succ k ih =>
      cases m with
      | zero =>
        rw [chain,show f = (fun _ => false) from funext h]
        exact killed_zero _
      | succ m =>
        intro p prime
        exact ih (h p prime) (by simp at le; simp; omega)
  | cons p ps ih =>
    cases m with
    | zero =>
      rw [chain,show f = (fun _ => false) from funext h,
        show T p (fun _ => false) = (fun _ => false) by funext n; simp [T]]
      exact ih (killed_zero 0) (by omega) (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    | succ m =>
      exact ih (h p (hp p (by simp))) (by simp at le; omega)
        (fun q hq => hp q (List.mem_cons_of_mem _ hq))

theorem quadratic_killed {f g : Coeff} {r : Nat} (kill : Killed (r+1) f)
    (h : Quadratic f g) : Killed (r-1) g := by
  induction h with
  | zero => exact killed_zero _
  | term ps len hp => exact killed_word kill (by omega) hp
  | sum _ _ ha hb => exact killed_sum ha hb

theorem squarefree_seed {f : Coeff} {r : Nat} {ps : List Nat}
    (kill : Killed (r+1) f) (hit : five r f 1 = true)
    (lead : ∀ p, oddPrime p → p%8=5 → Quadratic f (plus (T p f) (T 5 f)))
    (len : ps.length=r) (valid : Factors ps) (classes : ∀ p ∈ ps, p%8=5) :
    f (prod ps) = true :=
  seed (tower_of_correction hit (fun p hp h5 => quadratic_killed kill (lead p hp h5)))
    len valid classes

end HeckeSupport
