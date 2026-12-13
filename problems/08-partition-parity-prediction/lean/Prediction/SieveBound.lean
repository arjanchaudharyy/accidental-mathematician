import Cutoff.Prime

/- A rational-free truncation lemma for the large sieve denominator.
The full Euler product is ∏p/(p-ρ(p)). Multiplying the restricted
sum by ∏(p-ρ(p)) gives exactly the recursion 'kept' below. -/
namespace PredictorSieve
open DelayProof

def total : List Nat → Nat
  | [] => 1
  | p::ps => p * total ps

def kept (ρ : Nat → Nat) (Q : Nat) : List Nat → Nat → Nat
  | [], d => if d ≤ Q then 1 else 0
  | p::ps, d => (p-ρ p)*kept ρ Q ps d + ρ p*kept ρ Q ps (d*p)

def moment (ρ : Nat → Nat) : List Nat → Nat
  | [] => 0
  | p::ps => p * moment ρ ps + ρ p * p.log2 * total ps

def cost : List Nat → Nat → Nat
  | [], _ => 0
  | p::ps, i => (if p ∣ i then p.log2 else 0) + cost ps i

def average (ps : List Nat) : Nat → Nat
  | 0 => 0
  | n+1 => average ps n + cost ps (n+1)

private theorem cancel (ps : List Nat) (p n : Nat)
    (h : ∀ q ∈ ps, Prime q ∧ q ≠ p) (hp : Prime p) :
    cost ps (p*n) = cost ps n := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨hq,ne⟩ := h q (by simp)
    have cop : q.gcd p = 1 := by
      apply Nat.gcd_eq_one_iff.mpr
      intro c hc hd
      have := hq.2 c hc
      have := hp.2 c hd
      omega
    have div : q ∣ p*n ↔ q ∣ n := by
      rw [← Nat.dvd_gcd_mul_iff_dvd_mul, cop,Nat.one_mul]
    simp only [cost,div,ih (fun j hj => h j (by simp [hj]))]

theorem cost_le (ps : List Nat) (hp : ∀ p ∈ ps, Prime p) (nd : ps.Nodup)
    (n : Nat) (hn : 0 < n) : 2 ^ cost ps n ≤ n := by
  induction ps generalizing n with
  | nil => simp [cost]; omega
  | cons p ps ih =>
    obtain ⟨out,nu⟩ := List.nodup_cons.mp nd
    have pr := hp p (by simp)
    have tail : ∀ q ∈ ps, Prime q := fun q hq => hp _ (by simp [hq])
    rw [cost]
    split
    · rename_i hd
      obtain ⟨m,rfl⟩ := hd
      have hm : 0 < m := Nat.pos_of_ne_zero (by intro e; simp [e] at hn)
      rw [cancel ps p m (fun q hq => ⟨tail q hq,by intro e; subst q; contradiction⟩) pr,
          Nat.pow_add]
      exact Nat.mul_le_mul (Nat.log2_self_le (by have := pr.1; omega)) (ih tail nu m hm)
    · rw [Nat.zero_add]; exact ih tail nu n hn

theorem average_le (ps : List Nat) (hp : ∀ p ∈ ps, Prime p) (nd : ps.Nodup)
    (B n : Nat) (hn : n ≤ 2^B) : average ps n ≤ n*B := by
  induction n with
  | zero => simp [average]
  | succ n ih =>
    have ck := cost_le ps hp nd (n+1) (by omega)
    have le : cost ps (n+1) ≤ B := by
      apply Classical.byContradiction; intro h
      have e := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show B+1 ≤ cost ps (n+1) by omega)
      rw [Nat.pow_succ] at e
      omega
    rw [average,Nat.succ_mul]
    have := ih (by omega)
    omega

private theorem step_div (n p : Nat) (hp : 0 < p) :
    (n+1)/p = n/p + if p ∣ n+1 then 1 else 0 := by
  have a := Nat.mod_add_div n p
  have b := Nat.mod_add_div (n+1) p
  have c := Nat.mod_lt n hp
  have d := Nat.mod_lt (n+1) hp
  split
  · rename_i e
    have z := Nat.mod_eq_zero_of_dvd e
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [Nat.mul_add,Nat.mul_one]
    have y : n/p < (n+1)/p := by
      apply Nat.lt_of_mul_lt_mul_left
      exact show p*(n/p)<p*((n+1)/p) by omega
    have := Nat.mul_le_mul_left p y
    rw [Nat.mul_succ] at this
    omega
  · rename_i e
    have z : (n+1)%p ≠ 0 := fun h => e (Nat.dvd_of_mod_eq_zero h)
    have lt (i j : Nat) (h : i < j) : p*i+p ≤ p*j := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
    rcases Nat.lt_trichotomy (n/p) ((n+1)/p) with l|l|l
    · have := lt _ _ l; omega
    · omega
    · have := lt _ _ l; omega

private theorem av_cons (p : Nat) (hp : 0 < p) (ps : List Nat) (n : Nat) :
    average (p::ps) n = (n/p)*p.log2 + average ps n := by
  induction n with
  | zero => simp [average]
  | succ n ih =>
    rw [average,average,cost,ih,step_div _ _ hp, Nat.add_mul]
    split <;> simp only [Nat.one_mul,Nat.zero_mul] <;> omega

theorem moment_to_average (ρ : Nat → Nat) (ps : List Nat) (n : Nat)
    (localOK : ∀ p ∈ ps, Prime p ∧ p ≤ n ∧ ρ p ≤ 2) :
    n * moment ρ ps ≤ 4 * total ps * average ps n := by
  induction ps with
  | nil => simp [moment,average]
  | cons p ps ih =>
    obtain ⟨pr,hp,hr⟩ := localOK p (by simp)
    have pos := pr.1
    specialize ih (fun q hq => localOK q (by simp [hq]))
    have coarse : n ≤ 2 * (p*(n/p)) := by
      have := Nat.mod_add_div n p
      have := Nat.mod_lt n (show 0<p by omega)
      have h := Nat.mul_le_mul_left p ((Nat.le_div_iff_mul_le (show 0<p by omega)).2
        (show 1*p ≤ n by omega))
      rw [Nat.mul_one] at h
      omega
    have c : n * ρ p ≤ 4 * (p*(n/p)) := by
      have := Nat.mul_le_mul_left n hr
      omega
    rw [moment,total,av_cons _ (by omega),Nat.mul_add n,Nat.mul_add (4*_),Nat.add_comm _ (4*_ * average ps n)]
    apply Nat.add_le_add
    · rw [show n*(p*moment ρ ps) = p*(n*moment ρ ps) by ac_rfl,
          show 4*(p*total ps)*average ps n = p*(4*total ps*average ps n) by ac_rfl]
      exact Nat.mul_le_mul_left _ ih
    · rw [show n*(ρ p*p.log2*total ps) = n*ρ p*(p.log2*total ps) by ac_rfl,
          show 4*(p*total ps)*(n/p*p.log2) = 4*(p*(n/p))*(p.log2*total ps) by ac_rfl]
      exact Nat.mul_le_mul_right _ c

theorem moment_bound (ρ : Nat → Nat) (ps : List Nat) (B : Nat)
    (localOK : ∀ p ∈ ps, Prime p ∧ p ≤ 2^B ∧ ρ p ≤ 2) (nd : ps.Nodup) :
    moment ρ ps ≤ (4*B)*total ps := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos B)
  have h := moment_to_average ρ ps _ localOK
  have t := average_le ps (fun p hp => (localOK p hp).1) nd B _ (Nat.le_refl _)
  rw [show 2^B*(4*B*total ps) = 4*total ps*(2^B*B) by ac_rfl]
  exact Nat.le_trans h (Nat.mul_le_mul_left _ t)

private theorem markov (ρ : Nat → Nat) (ps : List Nat) (B : Nat)
    (localOK : ∀ p ∈ ps, 2 ≤ p ∧ ρ p ≤ p)
    (t d : Nat) (h : d ≤ 2^(2*t)) :
    B*total ps ≤ B*kept ρ (2^(2*B)) ps d + (moment ρ ps + t*total ps) := by
  induction ps generalizing t d with
  | nil =>
    rw [total,kept,moment]
    split
    · omega
    · rename_i e
      have : B < t := by
        apply Classical.byContradiction
        intro a
        exact e (Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by omega)))
      omega
  | cons p ps ih =>
    obtain ⟨pos,le⟩ := localOK p (by simp)
    specialize ih (fun q hq => localOK q (by simp [hq]))
    have l : 1 ≤ p.log2 := (Nat.le_log2 (by omega)).mpr pos
    have lg : p ≤ 2^(2*p.log2) :=
      Nat.le_trans (Nat.le_of_lt (Nat.lt_log2_self (n:=p))) (Nat.pow_le_pow_right (by decide) (by omega))
    have b : d*p ≤ 2^(2*(t+p.log2)) := by
      rw [Nat.mul_add,Nat.pow_add]
      exact Nat.mul_le_mul h lg
    have pair := Nat.add_le_add (Nat.mul_le_mul_left (p-ρ p) (ih _ _ h))
      (Nat.mul_le_mul_left (ρ p) (ih _ _ b))
    rw [← Nat.add_mul, Nat.sub_add_cancel le] at pair
    have rot (a b c d : Nat) :
        a*(b+(c+d)) = a*b+a*c+a*d := by rw [Nat.mul_add,Nat.mul_add,Nat.add_assoc]
    rw [rot,rot,Nat.add_mul t, Nat.mul_add (ρ p)] at pair
    rw [total,kept,moment, Nat.mul_add B]
    have combine (x y : Nat) : (p-ρ p)*x+ρ p*x=y ↔ p*x=y := by
      rw [← Nat.add_mul,Nat.sub_add_cancel le]
    have group (x : Nat) : (p-ρ p)*x+ρ p*x=p*x :=
      (combine x _).mpr rfl
    have reorder (a b c e f g z : Nat) :
        a+b+c+(e+f+(g+z)) = (a+e)+((b+f)+z+(c+g)) := by omega
    rw [reorder,group,group] at pair
    rw [Nat.mul_left_comm B p, Nat.mul_left_comm B (p-ρ p), Nat.mul_left_comm B (ρ p),
        Nat.mul_assoc (ρ p) p.log2, Nat.mul_left_comm t p]
    exact pair

/-- At least half the full weight survives the cutoff Q = Z^16 for Z = 2^B.
No asymptotic prime counting or Mertens estimate is required. -/
theorem half_weight (ρ : Nat → Nat) (ps : List Nat) (B : Nat)
    (localOK : ∀ p ∈ ps, Prime p ∧ p ≤ 2^B ∧ ρ p ≤ 2) (nd : ps.Nodup)
    (pos : 0 < B) :
    total ps ≤ 2 * kept ρ (2^(16*B)) ps 1 := by
  have a := moment_bound ρ ps B localOK nd
  have k : ∀ p ∈ ps, 2 ≤ p ∧ ρ p ≤ p := by
    intro p hp
    obtain ⟨pr,_,hr⟩ := localOK p hp
    exact ⟨pr.1,Nat.le_trans hr pr.1⟩
  have m := markov ρ ps (8*B) k 0 1 (by decide)
  rw [show 2*(8*B)=16*B by omega,Nat.zero_mul,Nat.add_zero,
      Nat.mul_assoc 8, Nat.mul_assoc 8] at m
  rw [Nat.mul_assoc 4] at a
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm B 2]
  omega

def valid (ps : List Nat) (n : Nat) : Bool :=
  ps.all (fun p => !(decide (p ∣ n)))

def unitWeight (ps : List Nat) (Z i : Nat) :=
  if valid ps i then Z/i else 0

def harmonic (ps : List Nat) (Z : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => harmonic ps Z n + unitWeight ps Z (n+1)

private theorem harmonic_mono (ps : List Nat) (Z i n : Nat) (h : i ≤ n) :
    harmonic ps Z i ≤ harmonic ps Z n := by
  induction n with
  | zero => rw [show i=0 by omega]; exact Nat.le_refl _
  | succ n ih =>
    by_cases e : i=n+1
    · rw [e]; exact Nat.le_refl _
    rw [harmonic]; have := ih (by omega); omega

private theorem divide_term (ps : List Nat) (Z n p : Nat) (hp : 0 < p)
    (h : p ∣ n+1) : p*unitWeight ps Z (n+1) ≤ unitWeight ps Z (n/p+1) := by
  have eq := step_div n p hp
  rw [if_pos h] at eq
  have eq' := Nat.mul_div_cancel' h
  rw [eq] at eq'
  unfold unitWeight
  by_cases g : valid ps (n+1) = true
  · have gg : valid ps (n/p+1) = true := by
      simp [valid] at g ⊢
      intro d hd hdd
      apply g _ hd
      rw [← eq']
      exact Nat.dvd_trans hdd (Nat.dvd_mul_left _ _)
    rw [if_pos g,if_pos gg]
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    rw [Nat.mul_right_comm,eq']
    exact Nat.mul_div_le _ _
  · simp [g]

private theorem harmonic_step (ps : List Nat) (Z p n : Nat) (hp : 0<p) :
    p*harmonic ps Z n ≤ p*harmonic (p::ps) Z n + harmonic ps Z (n/p) := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    rw [harmonic,harmonic,step_div n p hp,Nat.mul_add,Nat.mul_add p]
    split
    · rename_i h
      rw [harmonic] -- expand the last summand
      have := divide_term ps Z n p hp h
      omega
    · rename_i h
      have eq : unitWeight (p::ps) Z (n+1) = unitWeight ps Z (n+1) := by
        simp [unitWeight,valid,h]
      rw [eq,Nat.add_zero (n/p)]; omega

def denom (ρ : Nat → Nat) : List Nat → Nat
  | [] => 1
  | p::ps => (p-ρ p)*denom ρ ps

private theorem harmonic_prod (ps qs : List Nat) (Z : Nat) (hp : ∀ p ∈ ps, 0<p) :
    denom (fun _ => 1) ps * harmonic qs Z Z ≤ total ps * harmonic (ps.reverse++qs) Z Z := by
  induction ps generalizing qs with
  | nil => simp [total,denom]
  | cons p ps ih =>
    have pos := hp p (by simp)
    have step := harmonic_step qs Z p Z pos
    have h := harmonic_mono qs Z _ Z (Nat.div_le_self Z p)
    have s : (p-1)*harmonic qs Z Z ≤ p*harmonic (p::qs) Z Z := by
      rw [Nat.sub_mul,Nat.one_mul]; omega
    have r := ih (p::qs) (fun q hq => hp _ (by simp [hq]))
    simp only [denom,total,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [Nat.mul_right_comm,Nat.mul_comm _ (denom _ _),Nat.mul_assoc p]
    apply Nat.le_trans (Nat.mul_le_mul_left _ s)
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ r

private theorem harmonic_lower (Z B : Nat) (hz : 2^B ∣ Z) :
    B*Z ≤ 2*harmonic [] Z (2^B) := by
  induction B with
  | zero => simp
  | succ B ih =>
    have dv : 2^B ∣ Z := Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_right _ _) hz
    have base := ih dv
    have grow (i : Nat) (h : i ≤ 2^B) :
        harmonic [] Z (2^B) + i*(Z/2^(B+1)) ≤ harmonic [] Z (2^B+i) := by
      induction i with
      | zero => simp
      | succ i hi =>
        have l : Z/2^(B+1) ≤ unitWeight [] Z (2^B+i+1) := by
          simp only [unitWeight,valid,List.all_nil,↓reduceIte]
          exact Nat.div_le_div_left (by rw [Nat.pow_succ]; omega) (by omega)
        rw [← Nat.add_assoc,harmonic,Nat.succ_mul,← Nat.add_assoc]
        exact Nat.add_le_add (hi (by omega)) l
    have g := grow _ (Nat.le_refl _)
    have e : 2*(2^B*(Z/2^(B+1))) = Z := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (2^B), ← Nat.pow_succ]; exact Nat.mul_div_cancel' hz
    rw [Nat.succ_mul,show 2^(B+1) = 2^B+2^B by rw [Nat.pow_succ]; omega]
    omega

private theorem harmonic_end (ps : List Nat) (Z : Nat)
    (cover : ∀ p, Prime p → p ≤ Z → p ∈ ps) (i : Nat) (hi : i ≤ Z) :
    harmonic ps Z i ≤ Z := by
  have prime_factor (k : Nat) (hk : 2 ≤ k) : ∃ p, Prime p ∧ p ∣ k := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases h : Prime k
      · exact ⟨k,h,Nat.dvd_refl k⟩
      apply Classical.byContradiction
      intro ne
      apply h
      refine ⟨hk,?_⟩
      intro d hd
      have := Nat.le_of_dvd (by omega : 0 < k) hd
      have := Nat.pos_of_dvd_of_pos hd (by omega)
      by_cases he : 2 ≤ d ∧ d < k
      · obtain ⟨p,pr,pd⟩ := ih d he.2 he.1
        exact False.elim (ne ⟨p,pr,Nat.dvd_trans pd hd⟩)
      omega
  induction i with
  | zero => simp [harmonic]
  | succ i ih =>
    rw [harmonic,unitWeight]
    by_cases h : i = 0
    · subst i; simp [harmonic]; split <;> omega
    obtain ⟨p,pr,hd⟩ := prime_factor (i+1) (by omega)
    have mem := cover p pr (Nat.le_trans (Nat.le_of_dvd (Nat.succ_pos _) hd) hi)
    have bad : ¬valid ps (i+1) = true := by
      simp only [valid,List.all_eq_true]
      intro hh
      simpa [hd] using hh p mem
    rw [if_neg bad,Nat.add_zero]
    exact ih (by omega)

abbrev one (_ : Nat) : Nat := 1

theorem euler_lower (ps : List Nat) (B : Nat) (prime : ∀ p ∈ ps, Prime p)
    (cover : ∀ p, Prime p → p ≤ 2^B → p ∈ ps) :
    B * denom one ps ≤ 2 * total ps := by
  have m := harmonic_prod ps [] (2^B) (fun p hp => Nat.lt_of_lt_of_le (by decide) (prime p hp).1)
  have z := harmonic_end (ps.reverse++[]) (2^B)
    (fun p hp hle => by simpa using cover p hp hle) _ (Nat.le_refl _)
  have f := Nat.le_trans m (Nat.mul_le_mul_left _ z)
  have l := Nat.mul_le_mul_left (denom one ps) (harmonic_lower (2^B) B (Nat.dvd_refl _))
  rw [Nat.mul_left_comm _ 2,Nat.mul_left_comm _ B] at l
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos B)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans l (Nat.mul_le_mul_left _ f)

def exceptional (ρ : Nat → Nat) (ps : List Nat) :=
  ps.filter (fun p => ρ p == 1)

private theorem compare (ρ : Nat → Nat) (ps : List Nat)
    (ok : ∀ p ∈ ps, Prime p ∧ (ρ p = 1 ∨ ρ p = 2)) :
    denom ρ ps * denom one (exceptional ρ ps) * total ps ≤
      denom one ps * denom one ps * total (exceptional ρ ps) := by
  induction ps with
  | nil => simp [denom,total,exceptional]
  | cons p ps ih =>
    obtain ⟨pr,hr⟩ := ok p (by simp)
    have pos := pr.1
    specialize ih (fun q hq => ok q (by simp [hq]))
    have regroup (a b c d e f : Nat) : a*b*(c*d)*(e*f) = a*c*e*(b*d*f) := by ac_rfl
    have b := Nat.mul_le_mul_left ((p-1)*(p-1)*p) ih
    rcases hr with h|h
    · simp only [exceptional,List.filter_cons,h,show ((1 : Nat)==1) = true by decide,↓reduceIte,denom,total,one] at b ⊢
      rw [regroup,regroup (p-1)]
      exact b
    · have e : exceptional ρ (p::ps) = exceptional ρ ps := by simp [exceptional,h]
      simp only [e,denom,total,h]
      have cap : (p-2)*p ≤ (p-1)*(p-1) := by
        rw [Nat.sub_mul,Nat.mul_sub, Nat.sub_mul]
        simp only [Nat.one_mul,Nat.mul_one]; omega
      have lim := Nat.mul_le_mul cap ih
      simp only [one] at lim ⊢
      rw [show (p-2)*denom ρ ps*denom (fun _ => 1) (exceptional ρ ps)*(p*total ps) =
          ((p-2)*p)*(denom ρ ps*denom (fun _ => 1) (exceptional ρ ps)*total ps) by ac_rfl]
      rw [show (p-1)*denom (fun _ => 1) ps*((p-1)*denom (fun _ => 1) ps)*total (exceptional ρ ps) =
          (p-1)*(p-1)*(denom (fun _ => 1) ps*denom (fun _ => 1) ps*total (exceptional ρ ps)) by ac_rfl]
      exact lim

/-- The large-sieve denominator J at Q = 2^(16 B), restricted to the primes ≤ 2^B,
satisfies J ≥ B²/8 times the product of (p-1)/p over exceptional primes.
This is the cleared inequality. For ρ(p) < p, kept = J * denom. -/
theorem quadratic_lower (ρ : Nat → Nat) (ps : List Nat) (B : Nat)
    (ok : ∀ p ∈ ps, Prime p ∧ p ≤ 2^B ∧ (ρ p = 1 ∨ ρ p = 2))
    (cover : ∀ p, Prime p → p ≤ 2^B → p ∈ ps) (nd : ps.Nodup) (pos : 0 < B) :
    B^2 * denom ρ ps * denom one (exceptional ρ ps) ≤
      8 * kept ρ (2^(16*B)) ps 1 * total (exceptional ρ ps) := by
  have pr : ∀ p ∈ ps, Prime p := fun p hp => (ok p hp).1
  have tp : 0 < total ps := by
    clear cover ok nd
    induction ps with
    | nil => decide
    | cons p ps ih =>
      have h := (pr p (by simp)).1
      exact Nat.mul_pos (by omega : 0<p) (ih (fun q hq => pr q (by simp [hq])))
  have low := euler_lower ps B pr cover
  have cmp := compare ρ ps (fun p hp => ⟨pr p hp,(ok p hp).2.2⟩)
  have bound := half_weight ρ ps B (fun p hp => ⟨pr p hp,(ok p hp).2.1,
    by have := (ok p hp).2.2; omega⟩) nd pos
  apply Nat.le_of_mul_le_mul_right _ tp
  rw [Nat.pow_two]
  have aux := Nat.mul_le_mul_left (B*B) cmp
  rw [show B*B*(denom ρ ps * denom one (exceptional ρ ps) * total ps) =
      B*B*denom ρ ps * denom one (exceptional ρ ps) * total ps by ac_rfl] at aux
  apply Nat.le_trans aux
  have t := Nat.mul_le_mul_right (total (exceptional ρ ps))
    (Nat.mul_le_mul low (Nat.le_trans low (Nat.mul_le_mul_left 2 bound)))
  rw [show B*B*(denom one ps*denom one ps*total (exceptional ρ ps)) =
    B*denom one ps*(B*denom one ps)*total (exceptional ρ ps) by ac_rfl]
  rw [show 8=2*2*2 by decide]
  exact Nat.le_trans t (Nat.le_of_eq (by ac_rfl))

theorem denom_positive (ρ : Nat → Nat) (ps : List Nat) (hr : ∀ p ∈ ps, ρ p < p) :
    0 < denom ρ ps := by
  induction ps with
  | nil => simp [denom]
  | cons p ps ih =>
    exact Nat.mul_pos (Nat.sub_pos_of_lt (hr p (by simp)))
      (ih (fun q hq => hr q (by simp [hq])))

theorem kept_mono (ρ : Nat → Nat) (ps : List Nat) (d : Nat) {Q R : Nat} (h : Q ≤ R) :
    kept ρ Q ps d ≤ kept ρ R ps d := by
  induction ps generalizing d with
  | nil => rw [kept,kept]; split <;> split <;> omega
  | cons p ps ih =>
    rw [kept,kept]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih _)) (Nat.mul_le_mul_left _ (ih _))

/-- Cleared bound at any larger truncation, with positive denominator. -/
theorem sieve_lower (ρ : Nat → Nat) (ps : List Nat) (B Q : Nat)
    (ok : ∀ p ∈ ps, Prime p ∧ p ≤ 2^B ∧ (ρ p = 1 ∨ ρ p = 2))
    (hr : ∀ p ∈ ps, ρ p < p)
    (cover : ∀ p, Prime p → p ≤ 2^B → p ∈ ps) (nd : ps.Nodup)
    (pos : 0 < B) (le : 2^(16*B) ≤ Q) :
    0 < denom ρ ps ∧
    B^2 * denom ρ ps * denom one (exceptional ρ ps) ≤
      8 * kept ρ Q ps 1 * total (exceptional ρ ps) :=
  ⟨denom_positive ρ ps hr, Nat.le_trans (quadratic_lower ρ ps B ok cover nd pos)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (kept_mono ρ ps 1 le)))⟩

end PredictorSieve
