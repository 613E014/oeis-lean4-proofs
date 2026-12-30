import Std

/-!
# A299406, A210826 and the Liouville function

Dirichlet series are treated coefficientwise at positive integers. We prove
multiplicativity of convolution by a permutation of divisor lists, and reduce
the two defining convolution equations to finite identities on prime powers.
-/

namespace DirichletLiouville

abbrev Arith := Nat → Int

def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

instance (p : Nat) : Decidable (Prime p) :=
  decidable_of_iff (2 ≤ p ∧ (List.range p).all (fun d => decide (d ∣ p → d = 1))) (by
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, Prime]
    constructor
    · rintro ⟨hp,h⟩
      refine ⟨hp, fun d hd => ?_⟩
      have := Nat.le_of_dvd (by omega : 0 < p) hd
      by_cases e : d = p
      · exact Or.inr e
      · exact Or.inl (h d (by omega) hd)
    · rintro ⟨hp,h⟩
      exact ⟨hp, fun d l hd => (h d hd).resolve_right (by omega)⟩)

variable {p q a b m n d k : Nat}

private theorem Prime.pos (hp : Prime p) : 0 < p := by have := hp.1; omega

private theorem Prime.not_one (hp : Prime p) : ¬ p ∣ 1 := by
  intro h
  have := hp.1
  have := Nat.le_of_dvd (by decide : 0 < 1) h
  omega

private theorem Prime.coprime (hp : Prime p) (h : ¬ p ∣ a) : Nat.Coprime p a := by
  unfold Nat.Coprime
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with e|e
  · exact e
  · exact absurd (e ▸ Nat.gcd_dvd_right p a) h

private theorem Prime.split (hp : Prime p) (h : p ∣ a*b) : p ∣ a ∨ p ∣ b := by
  by_cases e : p ∣ a
  · exact Or.inl e
  · exact Or.inr ((hp.coprime e).dvd_of_dvd_mul_left h)

private theorem prime_exists (hn : 2 ≤ n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : Prime n
    · exact ⟨n,h,Nat.dvd_refl _⟩
    by_cases e : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
    · obtain ⟨d,hd,h₁,h₂⟩ := e
      have := Nat.pos_of_dvd_of_pos hd (by omega : 0 < n)
      have := Nat.le_of_dvd (by omega : 0 < n) hd
      obtain ⟨p,hp,dp⟩ := ih d (by omega) (by omega)
      exact ⟨p,hp,Nat.dvd_trans dp hd⟩
    · exact absurd ⟨hn,fun d hd => by
        by_cases h₁ : d = 1
        · exact Or.inl h₁
        · exact Or.inr (Classical.byContradiction fun h₂ => e ⟨d,hd,h₁,h₂⟩)⟩ h

/-- Prime exponent. Nonprimes and the unused argument n = 0 give zero. -/
def exponent (p n : Nat) : Nat :=
  if h : Prime p ∧ 0 < n ∧ p ∣ n then exponent p (n/p) + 1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self h.2.1 h.1.1

private theorem extract (hp : Prime p) (hn : 0 < n) :
    ∃ u, n = p^(exponent p n)*u ∧ ¬p ∣ u ∧ 0 < u := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : p ∣ n
    · have pos := Nat.div_pos (Nat.le_of_dvd hn h) hp.pos
      obtain ⟨u,e,hpu,hu⟩ := ih (n/p) (Nat.div_lt_self hn hp.1) pos
      refine ⟨u,?_,hpu,hu⟩
      rw [exponent]
      split
      · rw [Nat.pow_succ', Nat.mul_assoc, ←e, Nat.mul_div_cancel' h]
      next no => exact (no ⟨hp,hn,h⟩).elim
    · exact ⟨n,by rw [exponent]; simp [h],h,hn⟩

private theorem exponent_eq (hp : Prime p) (hu : 0 < a) (h : ¬p ∣ a) (e : Nat) :
    exponent p (p^e*a) = e := by
  induction e with
  | zero => rw [Nat.pow_zero, Nat.one_mul, exponent]; simp [h]
  | succ e ih =>
    have pos := Nat.mul_pos (Nat.pow_pos (n:=e) hp.pos) hu
    rw [Nat.pow_succ', Nat.mul_assoc, exponent]
    split
    · rw [Nat.mul_div_cancel_left _ hp.pos, ih]
    next no => exact (no ⟨hp, Nat.mul_pos hp.pos pos, Nat.dvd_mul_right _ _⟩).elim

private theorem exponent_mul (p : Nat) (ha : 0 < a) (hb : 0 < b) :
    exponent p (a*b) = exponent p a + exponent p b := by
  by_cases hp : Prime p
  · obtain ⟨u,eu,hpu,hu⟩ := extract hp ha
    obtain ⟨v,ev,hpv,hv⟩ := extract hp hb
    have ne : ¬p ∣ u*v := fun h => (hp.split h).elim hpu hpv
    have eq : a*b = p^(exponent p a + exponent p b)*(u*v) := by
      rw [Nat.pow_add, Nat.mul_mul_mul_comm, ←eu, ←ev]
    rw [eq, exponent_eq hp (Nat.mul_pos hu hv) ne]
  · have zero (n) : exponent p n = 0 := by rw [exponent]; simp [hp]
    simp [zero]

private theorem exponent_other (h : ¬p ∣ n) : exponent p n = 0 := by
  rw [exponent]
  simp [h]

private theorem exponent_pow (hp : Prime p) (e : Nat) : exponent p (p^e) = e := by
  simpa using exponent_eq hp (by decide : 0 < 1) hp.not_one e

private theorem exponent_neq (hp : Prime p) (ne : q ≠ p) (e : Nat) :
    exponent q (p^e) = 0 := by
  by_cases hq : Prime q
  · have cop : Nat.Coprime q p := hq.coprime (fun h => by
      have := (hp.2 _ h).resolve_right ne
      have := hq.1
      omega)
    apply exponent_other
    intro d
    have := (cop.pow_right e).eq_one_of_dvd d
    have := hq.1
    omega
  · rw [exponent]; simp [hq]

private theorem prime_induction {P : Nat → Prop} (base : P 1)
    (step : ∀ p e u, Prime p → 0 < u → ¬p ∣ u → P u → P (p^e*u)) (hn : 0 < n) :
    P n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 1
    · exact h.symm ▸ base
    obtain ⟨p,hp,d⟩ := prime_exists (by omega : 2 ≤ n)
    obtain ⟨u,eu,hpu,hu⟩ := extract hp hn
    have lu : u < n := by
      have l := Nat.le_of_dvd hn (show u ∣ n from ⟨_, eu.trans (Nat.mul_comm _ _)⟩)
      have : u ≠ n := fun e => hpu (e.symm ▸ d)
      omega
    rw [eu]
    exact step p _ u hp hu hpu (ih u lu hu)

/-! ## Multiplicative extension from a single sequence of prime-power values -/

def Multiplicative (f : Arith) : Prop :=
  f 1 = 1 ∧ ∀ a b : Nat, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b

variable {f g w : Arith}

private theorem mult_ext (hf : Multiplicative f) (hg : Multiplicative g)
    (h : ∀ p, Prime p → ∀ e : Nat, f (p^e) = g (p^e)) (hn : 0 < n) : f n = g n := by
  refine prime_induction (P:=fun m => f m = g m) (hf.1.trans hg.1.symm) ?_ hn
  intro p e u hp hu hpu ih
  have cop := (hp.coprime hpu).pow_left e
  have pe := Nat.pow_pos (n:=e) hp.pos
  rw [hf.2 _ _ pe hu cop, hg.2 _ _ pe hu cop, h p hp e, ih]

def prodUp (w : Arith) (n : Nat) : Nat → Int
  | 0 => 1
  | k+1 => prodUp w n k * w (exponent (k+1) n)

/-- Product of w(v_p(n)) over primes through n, assuming w(0) = 1. -/
def euler (w : Arith) (n : Nat) := prodUp w n n

def sumUp (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sumUp n k + exponent (k+1) n

/-- Number of prime factors counted with multiplicity. -/
def Omega (n : Nat) := sumUp n n

def liouville (n : Nat) : Int := (-1)^Omega n

private theorem bound_change (hw : w 0 = 1) (hn : 0 < n) (l : n ≤ k) :
    prodUp w n k = euler w n ∧ sumUp n k = Omega n := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : n = k+1
    · subst n; exact ⟨rfl,rfl⟩
    have no : ¬k+1 ∣ n := fun h => by have := Nat.le_of_dvd hn h; omega
    obtain ⟨a,b⟩ := ih (by omega)
    simp [prodUp,sumUp,exponent_other no,hw,a,b]

private theorem at_one (hw : w 0 = 1) : euler w 1 = 1 ∧ Omega 1 = 0 := by
  have zero : exponent 1 1 = 0 := by rw [exponent]; simp [Prime]
  simp [euler, Omega, prodUp, sumUp, zero, hw]

private theorem euler_pow_aux (hw : w 0 = 1) (hp : Prime p) (e k : Nat) :
    prodUp w (p^e) k = (if p ≤ k then w e else 1) ∧
    sumUp (p^e) k = (if p ≤ k then e else 0) := by
  induction k with
  | zero => simp [prodUp,sumUp,Nat.not_le_of_lt hp.pos]
  | succ k ih =>
    rw [prodUp, sumUp, ih.1, ih.2]
    by_cases h : k+1 = p
    · rw [h, exponent_pow hp]
      simp [show ¬p ≤ k by omega]
    · simp [exponent_neq hp h, hw, show p ≤ k+1 ↔ p ≤ k by omega]

private theorem at_power (hw : w 0 = 1) (hp : Prime p) (e : Nat) :
    euler w (p^e) = w e ∧ Omega (p^e) = e := by
  by_cases h : e = 0
  · subst e; rw [Nat.pow_zero, hw]; exact at_one hw
  have l : p ≤ p^e := by
    simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ e)
  simpa only [euler, Omega, ite_eq_left l] using euler_pow_aux hw hp e (p^e)

private theorem prod_mul (hw : w 0 = 1) (ha : 0 < a) (hb : 0 < b) (cop : Nat.Coprime a b)
    (k : Nat) : prodUp w (a*b) k = prodUp w a k * prodUp w b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have loc : w (exponent (k+1) (a*b)) = w (exponent (k+1) a) * w (exponent (k+1) b) := by
      by_cases hp : Prime (k+1)
      · rw [exponent_mul _ ha hb]
        by_cases h : k+1 ∣ a
        · have nb : ¬k+1 ∣ b := fun d => Nat.not_coprime_of_dvd_of_dvd hp.1 h d cop
          simp [exponent_other nb, hw]
        · simp [exponent_other h, hw]
      · have zero (n : Nat) : exponent (k+1) n = 0 := by rw [exponent]; simp [hp]
        simp [zero, hw]
    rw [prodUp,prodUp,prodUp,ih,loc]
    ac_rfl

private theorem bounds (ha : 0 < a) (hb : 0 < b) :
    a ≤ a*b ∧ b ≤ a*b := ⟨Nat.le_mul_of_pos_right a hb, Nat.le_mul_of_pos_left b ha⟩

theorem euler_multiplicative (hw : w 0 = 1) : Multiplicative (euler w) := by
  refine ⟨(at_one hw).1, ?_⟩
  intro a b ha hb cop
  unfold euler
  rw [prod_mul hw ha hb cop, (bound_change hw ha (bounds ha hb).1).1,
    (bound_change hw hb (bounds ha hb).2).1]
  rfl

theorem omega_add (ha : 0 < a) (hb : 0 < b) : Omega (a*b) = Omega a + Omega b := by
  have add (k : Nat) : sumUp (a*b) k = sumUp a k + sumUp b k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [sumUp,sumUp,sumUp,ih,exponent_mul _ ha hb]
      omega
  unfold Omega
  rw [add, (bound_change (w:=fun _ => 1) rfl ha (bounds ha hb).1).2,
    (bound_change (w:=fun _ => 1) rfl hb (bounds ha hb).2).2]
  rfl

theorem liouville_mul (ha : 0 < a) (hb : 0 < b) :
    liouville (a*b) = liouville a * liouville b := by
  simp only [liouville,omega_add ha hb,Int.pow_add]

theorem liouville_power (hp : Prime p) (e : Nat) : liouville (p^e) = (-1)^e := by
  unfold liouville
  rw [(at_power (w:=fun _ => 1) rfl hp e).2]

/-- The local coefficient of 1/(1-X^k). -/
def multiple (k e : Nat) : Int := if k ∣ e then 1 else 0

/-- Coefficients of ζ(ks). The global indicator interpretation is proved below. -/
def power (k : Nat) := euler (multiple k)

private theorem multiple_zero (k : Nat) : multiple k 0 = 1 := by simp [multiple]

private theorem power_mult (k : Nat) : Multiplicative (power k) :=
  euler_multiplicative (multiple_zero k)

private theorem power_local (k : Nat) (hp : Prime p) (e : Nat) :
    power k (p^e) = multiple k e := (at_power (multiple_zero k) hp e).1

private theorem at_exact_power (hm : 0 < m) (k : Nat) : power k (m^k) = 1 := by
  have exp (p e : Nat) : exponent p (m^e) = e * exponent p m := by
    induction e with
    | zero =>
      rw [Nat.pow_zero, exponent]
      split
      next h => exact (h.1.not_one h.2.2).elim
      next => simp
    | succ e ih => rw [Nat.pow_succ, exponent_mul p (Nat.pow_pos hm) hm, ih, Nat.succ_mul]
  have prod (u : Nat) : prodUp (multiple k) (m^k) u = 1 := by
    induction u with
    | zero => rfl
    | succ u ih => rw [prodUp, ih, exp]; simp [multiple,Nat.dvd_mul_right]
  exact prod _

private theorem power_cases (k : Nat) (hn : 0 < n) :
    power k n = 0 ∨ (power k n = 1 ∧ ∃ m, 0 < m ∧ n = m^k) := by
  refine prime_induction (P:=fun n =>
    power k n = 0 ∨ (power k n = 1 ∧ ∃ m, 0 < m ∧ n = m^k))
    (Or.inr ⟨(power_mult k).1, 1, by decide, (Nat.one_pow k).symm⟩) ?_ hn
  intro p e u hp hu hpu ih
  rw [(power_mult k).2 _ _ (Nat.pow_pos hp.pos) hu ((hp.coprime hpu).pow_left e),
    power_local k hp, multiple]
  split
  next h =>
    rcases ih with z | ⟨one,m,pos,rfl⟩
    · simp [z]
    obtain ⟨t,rfl⟩ := h
    refine Or.inr ⟨by simp [one], p^t*m, Nat.mul_pos (Nat.pow_pos hp.pos) pos, ?_⟩
    rw [Nat.mul_pow, ←Nat.pow_mul, Nat.mul_comm k t]
  next => simp

theorem power_indicator (k : Nat) (hn : 0 < n) :
    (power k n = 1 ↔ ∃ m, 0 < m ∧ n = m^k) ∧
    (power k n = 0 ↔ ¬ ∃ m, 0 < m ∧ n = m^k) := by
  have pos : (∃ m, 0 < m ∧ n = m^k) → power k n = 1 := by
    rintro ⟨m,hm,rfl⟩
    exact at_exact_power hm k
  rcases power_cases k hn with e|⟨e,h⟩
  · have no : ¬ ∃ m, 0 < m ∧ n = m^k := fun h => by have := pos h; omega
    simp [e, no]
  · simp [e, h]

/-! ## Dirichlet convolution -/

def divisors (n : Nat) : List Nat :=
  (List.range (n+1)).filter (fun d => decide (d ∣ n))

def conv (f g : Arith) (n : Nat) : Int :=
  ((divisors n).map (fun d => f d * g (n/d))).sum

private theorem mem_div (hn : 0 < n) : d ∈ divisors n ↔ d ∣ n := by
  simp only [divisors, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn h), h⟩⟩

private theorem nodup_div (n : Nat) : (divisors n).Nodup :=
  List.Pairwise.filter _ List.nodup_range

private theorem map_nodup (l : List Nat) (h : l.Nodup) (f : Nat → Nat)
    (inj : ∀ x y, f x = f y → x = y) : (l.map f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact h.imp (fun {x y} ne e => ne (inj x y e))

private theorem sum_perm {l r : List Int} (h : l.Perm r) : l.sum = r.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Right cancellation for every convolution kernel with leading coefficient 1. -/
theorem conv_unique {u : Arith} (hg : g 1 = 1)
    (eq : ∀ n, 0 < n → conv f g n = conv u g n) (hn : 0 < n) :
    f n = u n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have h := eq n hn
    have e : (((List.range n).filter (fun d => decide (d ∣ n))).map
        (fun d => f d * g (n/d))) =
        (((List.range n).filter (fun d => decide (d ∣ n))).map
        (fun d => u d * g (n/d))) := by
      apply List.map_congr_left
      intro d hd
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hd
      rw [ih d hd.1 (Nat.pos_of_dvd_of_pos hd.2 hn)]
    simp only [conv, divisors, List.range_succ, List.filter_append, List.map_append,
      List.sum_append, e] at h
    simpa [Nat.div_self hn, hg] using h

private theorem divisors_prod (ha : 0 < a) (hb : 0 < b) (cop : Nat.Coprime a b) :
    (divisors (a*b)).Perm
      ((divisors a).flatMap (fun x => (divisors b).map (fun y => x*y))) := by
  have nd (l : List Nat) (hl : l.Nodup) (hd : ∀ x ∈ l, x ∣ a) :
      (l.flatMap (fun x => (divisors b).map (fun y => x*y))).Nodup := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      have dx := hd x (by simp)
      have hx := Nat.pos_of_dvd_of_pos dx ha
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨map_nodup _ (nodup_div b) _ (fun _ _ e => Nat.eq_of_mul_eq_mul_left hx e),
        ih hl.2 (fun t ht => hd t (by simp [ht])), ?_⟩
      intro z hz w hw he
      subst w
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      obtain ⟨u,hu,hv⟩ := List.mem_flatMap.mp hw
      obtain ⟨v,hv,eq⟩ := List.mem_map.mp hv
      have du := hd u (by simp [hu])
      have xv := (cop.coprime_dvd_left dx).coprime_dvd_right ((mem_div hb).mp hv)
      have uy := (cop.coprime_dvd_left du).coprime_dvd_right ((mem_div hb).mp hy)
      have xu := xv.dvd_of_dvd_mul_right (show x ∣ u*v from ⟨y,eq⟩)
      have ux := uy.dvd_of_dvd_mul_right (show u ∣ x*y from ⟨v,eq.symm⟩)
      exact hl.1 ((Nat.dvd_antisymm ux xu) ▸ hu)
  apply (List.perm_ext_iff_of_nodup (nodup_div _)
    (nd _ (nodup_div a) (fun _ h => (mem_div ha).mp h))).mpr
  intro z
  rw [mem_div (Nat.mul_pos ha hb)]
  simp only [List.mem_flatMap,List.mem_map,mem_div ha,mem_div hb]
  constructor
  · intro hz
    exact ⟨_, Nat.gcd_dvd_right z a, _, Nat.gcd_dvd_right z b,
      (cop.gcd_mul z).symm.trans (Nat.gcd_eq_left hz)⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact Nat.mul_dvd_mul hx hy

private theorem sum_product (l r : List Nat) (x y z : Arith)
    (h : ∀ u ∈ l, ∀ v ∈ r, z (u*v) = x u * y v) :
    ((l.flatMap (fun u => r.map (fun v => u*v))).map z).sum =
    (l.map x).sum * (r.map y).sum := by
  have inner (u : Nat) (hu : u ∈ l) :
      ((r.map (fun v => u*v)).map z).sum = x u * (r.map y).sum := by
    induction r with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons,List.sum_cons,h u hu v (by simp),
        ih (fun s hs w hw => h s hs w (by simp [hw])),Int.mul_add]
  induction l with
  | nil => simp
  | cons u us ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, inner u (by simp),
      ih (fun s hs => h s (by simp [hs])) (fun s hs => inner s (by simp [hs])),
      List.map_cons,List.sum_cons,Int.add_mul]

theorem conv_multiplicative (hf : Multiplicative f) (hg : Multiplicative g) :
    Multiplicative (conv f g) := by
  constructor
  · change ((([1] : List Nat).map (fun d => f d * g (1/d))).sum) = 1
    simp [hf.1,hg.1]
  intro a b ha hb cop
  unfold conv
  rw [sum_perm ((divisors_prod ha hb cop).map _)]
  apply sum_product
  intro x hx y hy
  have dx := (mem_div ha).mp hx
  have dy := (mem_div hb).mp hy
  have px := Nat.pos_of_dvd_of_pos dx ha
  have py := Nat.pos_of_dvd_of_pos dy hb
  have qx := Nat.div_pos (Nat.le_of_dvd ha dx) px
  have qy := Nat.div_pos (Nat.le_of_dvd hb dy) py
  have left := (cop.coprime_dvd_left dx).coprime_dvd_right dy
  have right := (cop.coprime_dvd_left (Nat.div_dvd_of_dvd dx)).coprime_dvd_right
    (Nat.div_dvd_of_dvd dy)
  have eq : a*b / (x*y) = (a/x)*(b/y) := by
    apply Nat.div_eq_of_eq_mul_right (Nat.mul_pos px py)
    rw [Nat.mul_mul_mul_comm, Nat.mul_div_cancel' dx, Nat.mul_div_cancel' dy]
  rw [hf.2 _ _ px py left, eq, hg.2 _ _ qx qy right]
  ac_rfl

/-! ## Ordinary Cauchy products of the local factors -/

def cauchy (f g : Arith) (e : Nat) : Int :=
  ((List.range (e+1)).map (fun i => f i * g (e-i))).sum

private theorem div_pow (hp : Prime p) (e : Nat) :
    (divisors (p^e)).Perm ((List.range (e+1)).map (fun i => p^i)) := by
  have inj (x y : Nat) (h : p^x = p^y) : x = y := by
    rcases Nat.lt_trichotomy x y with l|eq|l
    · exact absurd h (Nat.ne_of_lt (Nat.pow_lt_pow_right hp.1 l))
    · exact eq
    · exact absurd h.symm (Nat.ne_of_lt (Nat.pow_lt_pow_right hp.1 l))
  apply (List.perm_ext_iff_of_nodup (nodup_div _) (map_nodup _ List.nodup_range _ inj)).mpr
  intro d
  rw [mem_div (Nat.pow_pos hp.pos), List.mem_map]
  constructor
  · intro h
    induction e generalizing d with
    | zero =>
      have u := Nat.le_of_dvd (Nat.pow_pos hp.pos) h
      have := Nat.pos_of_dvd_of_pos h (Nat.pow_pos hp.pos)
      rw [Nat.pow_zero] at u
      exact ⟨0,by simp,by simp; omega⟩
    | succ e ih =>
      by_cases hd : p ∣ d
      · obtain ⟨t,rfl⟩ := hd
        rw [Nat.pow_succ'] at h
        obtain ⟨i,hi,eq⟩ := ih t (Nat.dvd_of_mul_dvd_mul_left hp.pos h)
        exact ⟨i+1, List.mem_range.mpr (Nat.succ_lt_succ (List.mem_range.mp hi)),
          by rw [Nat.pow_succ', eq]⟩
      · have eq := ((hp.coprime hd).pow_left (e+1)).symm.eq_one_of_dvd h
        exact ⟨0,by simp,eq.symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact Nat.pow_dvd_pow _ (Nat.le_of_lt_succ (List.mem_range.mp hi))

private theorem conv_local {F G : Arith} (hp : Prime p)
    (hf : ∀ i : Nat, f (p^i) = F i) (hg : ∀ i : Nat, g (p^i) = G i) (e : Nat) :
    conv f g (p^e) = cauchy F G e := by
  unfold conv cauchy
  rw [sum_perm ((div_pow hp e).map _), List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  have l := Nat.le_of_lt_succ (List.mem_range.mp hi)
  have q : p^e / p^i = p^(e-i) := by
    apply Nat.div_eq_of_eq_mul_right (Nat.pow_pos hp.pos)
    rw [←Nat.pow_add, Nat.add_sub_of_le l]
  simp only [Function.comp_apply, hf, q, hg]

private theorem sum_add (l : List Nat) (f g : Arith) :
    (l.map (fun i => f i + g i)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- Multiplying the local relation g(X) = q(X) + X^d g(X) by f(X). -/
private theorem shift {q : Arith} (f : Arith) (d : Nat)
    (init : ∀ j, j < d → g j = q j) (rec : ∀ j, g (j+d) = g j + q (j+d)) (n : Nat) :
    cauchy f g (n+d) = cauchy f g n + cauchy f q (n+d) := by
  have aux (r : Nat) (lr : r ≤ d) :
      ((List.range (n+1+r)).map (fun i => f i * g (n+d-i))).sum =
        cauchy f g n + ((List.range (n+1+r)).map (fun i => f i * q (n+d-i))).sum := by
    induction r with
    | zero =>
      have h : (List.range (n+1)).map (fun i => f i * g (n+d-i)) =
          (List.range (n+1)).map (fun i => f i * g (n-i) + f i * q (n+d-i)) := by
        apply List.map_congr_left
        intro i hi
        have := List.mem_range.mp hi
        rw [show n+d-i = n-i+d by omega, rec, Int.mul_add]
      rw [Nat.add_zero,h,sum_add]
      rfl
    | succ r ih =>
      rw [←Nat.add_assoc, List.range_succ, List.map_append, List.map_append,
        List.sum_append, List.sum_append, ih (by omega)]
      simp only [List.map_singleton,List.sum_singleton,init _ (by omega : n+d-(n+1+r) < d)]
      omega
  have h := aux d (Nat.le_refl _)
  rw [show n+1+d=n+d+1 by omega] at h
  exact h

private theorem delta_shift (f : Arith) (d : Nat) (hd : 0 < d) (n : Nat) :
    cauchy f (multiple d) (n+d) = cauchy f (multiple d) n + f (n+d) := by
  let delta : Arith := fun i => if i = 0 then 1 else 0
  have init (j) (l : j < d) : multiple d j = delta j := by
    by_cases e : j = 0
    · simp [multiple,delta,e]
    · have no : ¬d ∣ j := fun h => by have := Nat.le_of_dvd (by omega : 0 < j) h; omega
      simp [multiple,delta,e,no]
  have eq (j) : multiple d (j+d) = multiple d j + delta (j+d) := by
    simp [multiple,delta,show d ≠ 0 by omega,Nat.dvd_add_left]
  have reduce (u : Nat) : cauchy f delta u = f u := by
    rw [cauchy,List.range_succ,List.map_append,List.sum_append]
    have zero (l : List Nat) (lt : ∀ j ∈ l, j < u) :
        (l.map (fun i => f i * delta (u-i))).sum = 0 := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        have hi := lt i (by simp)
        rw [List.map_cons,List.sum_cons,ih (fun j hj => lt j (by simp [hj]))]
        simp [delta, show u-i ≠ 0 by omega]
    rw [zero _ (fun _ h => List.mem_range.mp h)]
    simp [delta]
  rw [shift f d init eq n, reduce]

/-! ## The local equations -/

/-- Period 6 with values 1, 1, 0, −1, −1, 0. -/
def localA (e : Nat) : Int :=
  if e % 6 < 2 then 1 else if e % 6 = 3 ∨ e % 6 = 4 then -1 else 0

/-- Period 3 with values 1, −1, 0. -/
def localB (e : Nat) : Int :=
  if e % 3 = 0 then 1 else if e % 3 = 1 then -1 else 0

private theorem b_series (e : Nat) :
    cauchy localB (multiple 1) e = multiple 3 e := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [delta_shift _ 1 (by decide), ih]
    simp only [localB, multiple]
    repeat' split
    all_goals omega

private theorem square_product (e : Nat) :
    cauchy localA (multiple 2) e = if e%6 < 3 then 1 else 0 := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    by_cases l : e < 2
    · rcases (by omega : e = 0 ∨ e = 1) with rfl|rfl <;> decide
    obtain ⟨n,rfl⟩ : ∃ n, e = n+2 := ⟨e-2, by omega⟩
    rw [delta_shift _ 2 (by decide), ih n (by omega)]
    unfold localA
    repeat' split
    all_goals omega

private theorem a_series (e : Nat) :
    cauchy localA (cauchy (multiple 2) (multiple 3)) e = ((e/6:Nat):Int)+1 := by
  have init (j : Nat) (hj : j < 3) :
      cauchy (multiple 2) (multiple 3) j = multiple 2 j := by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl|rfl|rfl <;> decide
  induction e using Nat.strongRecOn with
  | ind e ih =>
    by_cases l : e < 3
    · rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl|rfl|rfl <;> decide
    obtain ⟨n,rfl⟩ : ∃ n, e = n+3 := ⟨e-3, by omega⟩
    rw [shift localA 3 init (delta_shift (multiple 2) 3 (by decide)) n,
      ih n (by omega), square_product]
    split <;> omega

private theorem h_series (e : Nat) :
    cauchy (multiple 1) (multiple 6) e = ((e/6:Nat):Int)+1 := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    by_cases l : e < 6
    · rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5)
        with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    obtain ⟨n,rfl⟩ : ∃ n, e = n+6 := ⟨e-6, by omega⟩
    rw [delta_shift _ 6 (by decide), ih n (by omega), show multiple 1 (n+6) = 1 by
      simp [multiple]]
    omega

private theorem sign (e : Nat) : (-1 : Int)^e = if e%2 = 0 then 1 else -1 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [Int.pow_succ, ih]
    repeat' split
    all_goals omega

private theorem factor_local (e : Nat) : localA e = (-1 : Int)^e * localB e := by
  rw [sign]
  unfold localA localB
  repeat' split
  all_goals omega

private theorem formula_local (e : Nat) :
    localA e = if e%3 < 2 then (-1 : Int)^(e%3 + e%6) else 0 := by
  rw [sign]
  unfold localA
  repeat' split
  all_goals omega

/-! ## Global sequences and their defining equations -/

def A := euler localA
def B := euler localB
def ones : Arith := fun _ => 1
def G := conv (power 2) (power 3)
def H := conv ones (power 6)

/-- Clearing ζ(2s)ζ(3s) from the defining series for A299406. -/
def IsA (u : Arith) : Prop := ∀ n, 0 < n → conv u G n = H n

/-- Coefficient equation of the Lambert series for A210826. -/
def IsB (u : Arith) : Prop :=
  ∀ n, 0 < n → ((divisors n).map u).sum = power 3 n

private theorem ones_mult : Multiplicative ones := ⟨rfl,fun _ _ _ _ _ => rfl⟩

private theorem ones_pow (p e : Nat) : ones (p^e) = multiple 1 e := by
  simp [ones,multiple]

theorem A_multiplicative : Multiplicative A := euler_multiplicative (w:=localA) rfl

theorem B_multiplicative : Multiplicative B := euler_multiplicative (w:=localB) rfl

private theorem A_pow (hp : Prime p) (e : Nat) : A (p^e) = localA e :=
  (at_power (w:=localA) rfl hp e).1

theorem A_prime_power (hp : Prime p) (e : Nat) :
    A (p^e) = if e%3 < 2 then (-1 : Int)^(e%3 + e%6) else 0 :=
  (A_pow hp e).trans (formula_local e)

theorem B_prime_power (hp : Prime p) (e : Nat) :
    B (p^e) = (if e%3 = 0 then 1 else if e%3 = 1 then -1 else 0) :=
  (at_power (w:=localB) rfl hp e).1

private theorem B_pow (hp : Prime p) (e : Nat) : B (p^e) = localB e :=
  B_prime_power hp e

private theorem G_mult : Multiplicative G :=
  conv_multiplicative (power_mult 2) (power_mult 3)

theorem A_dirichlet : IsA A := by
  intro n hn
  refine mult_ext (conv_multiplicative A_multiplicative G_mult)
    (conv_multiplicative ones_mult (power_mult 6)) ?_ hn
  intro p hp e
  have gp := conv_local hp (power_local 2 hp) (power_local 3 hp)
  unfold G H
  rw [conv_local hp (A_pow hp) gp, conv_local hp (ones_pow p) (power_local 6 hp),
      a_series, h_series]

private theorem conv_ones (u : Arith) (n : Nat) :
    conv u ones n = ((divisors n).map u).sum := by simp [conv,ones]

theorem B_lambert : IsB B := by
  intro n hn
  rw [←conv_ones]
  refine mult_ext (conv_multiplicative B_multiplicative ones_mult) (power_mult 3) ?_ hn
  intro p hp e
  rw [conv_local hp (B_pow hp) (ones_pow p), b_series, power_local 3 hp]

theorem B_cube (hn : 0 < n) :
    (((divisors n).map B).sum = 1 ↔ ∃ m, 0 < m ∧ n = m^3) ∧
    (((divisors n).map B).sum = 0 ↔ ¬ ∃ m, 0 < m ∧ n = m^3) := by
  rw [B_lambert _ hn]
  exact power_indicator 3 hn

theorem A_unique (h : IsA f) (hn : 0 < n) : f n = A n :=
  conv_unique G_mult.1 (fun m hm => (h m hm).trans (A_dirichlet m hm).symm) hn

theorem B_unique (h : IsB f) (hn : 0 < n) : f n = B n := by
  apply conv_unique (g:=ones) rfl _ hn
  intro m hm
  rw [conv_ones, conv_ones, h m hm, B_lambert m hm]

/-- The factorization for the explicit multiplicative functions. -/
theorem A_eq_liouville_B (hn : 0 < n) : A n = liouville n * B n := by
  have mult : Multiplicative (fun m => liouville m * B m) := by
    constructor
    · have h := (at_one (w:=localA) rfl).2
      simp [liouville, h, B_multiplicative.1]
    · intro a b ha hb cop
      dsimp
      rw [liouville_mul ha hb, B_multiplicative.2 a b ha hb cop]
      ac_rfl
  refine mult_ext A_multiplicative mult ?_ hn
  intro p hp e
  rw [A_pow hp, liouville_power hp, B_pow hp, factor_local]

/-- A299406 for arbitrary solutions of the two OEIS coefficient equations. -/
theorem conjecture (ha : IsA f) (hb : IsB g) (hn : 0 < n) :
    f n = (-1 : Int)^Omega n * g n := by
  rw [A_unique ha hn, B_unique hb hn]
  exact A_eq_liouville_B hn

/-! ## The kernels as counts of positive ordered pairs -/

def pairs (k l n : Nat) : List (Nat × Nat) :=
  ((List.range (n+1)).flatMap (fun u => (List.range (n+1)).map (fun v => (u,v)))).filter
    (fun t => decide (0 < t.1 ∧ 0 < t.2 ∧ t.1^k * t.2^l = n))

private theorem pairs_nodup (k l n : Nat) : (pairs k l n).Nodup := by
  have nd (s : List Nat) (hs : s.Nodup) :
      (s.flatMap (fun u => (List.range (n+1)).map (fun v => (u,v)))).Nodup := by
    induction s with
    | nil => simp
    | cons u us ih =>
      rw [List.nodup_cons] at hs
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨?_, ih hs.2, ?_⟩
      · unfold List.Nodup
        rw [List.pairwise_map]
        exact List.nodup_range.imp (fun {_ _} ne e => ne (congrArg Prod.snd e))
      · intro z hz w hw eq
        subst w
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
        obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp hw
        obtain ⟨x,_,eq⟩ := List.mem_map.mp h
        have tu : t = u := congrArg Prod.fst eq
        exact hs.1 (tu ▸ ht)
  exact List.Pairwise.filter _ (nd _ List.nodup_range)

private theorem mem_pairs {l u v : Nat} (hk : 0 < k) (hl : 0 < l) :
    (u,v) ∈ pairs k l n ↔ 0 < u ∧ 0 < v ∧ u^k*v^l = n := by
  rw [pairs,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  obtain ⟨hu,hv,eq⟩ := h
  have le₁ : u ≤ u^k := by simpa using Nat.pow_le_pow_right hu hk
  have le₂ : v ≤ v^l := by simpa using Nat.pow_le_pow_right hv hl
  have b := bounds (Nat.pow_pos (n:=k) hu) (Nat.pow_pos (n:=l) hv)
  exact List.mem_flatMap.mpr ⟨u, List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨v,List.mem_range.mpr (by omega),rfl⟩⟩

theorem pairs_spec {l : Nat} (hk : 0 < k) (hl : 0 < l) (n : Nat) :
    (pairs k l n).Nodup ∧
    ∀ u v, (u,v) ∈ pairs k l n ↔ 0 < u ∧ 0 < v ∧ u^k*v^l = n :=
  ⟨pairs_nodup _ _ _, fun _ _ => mem_pairs hk hl⟩

private theorem pow_inj {x y : Nat} (hk : 0 < k) (e : x^k = y^k) : x = y := by
  rcases Nat.lt_trichotomy x y with h|h|h
  · exact absurd e (Nat.ne_of_lt (Nat.pow_lt_pow_left h (by omega)))
  · exact h
  · exact absurd e.symm (Nat.ne_of_lt (Nat.pow_lt_pow_left h (by omega)))

private theorem first_nodup {l : Nat} (hk : 0 < k) (hl : 0 < l) :
    ((pairs k l n).map (fun t => t.1^k)).Nodup := by
  have aux (s : List (Nat × Nat)) (hs : s.Nodup) (mem : ∀ t ∈ s, t ∈ pairs k l n) :
      (s.map (fun t => t.1^k)).Nodup := by
    induction s with
    | nil => simp
    | cons t ts ih =>
      obtain ⟨u,v⟩ := t
      rw [List.nodup_cons] at hs
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_, ih hs.2 (fun t ht => mem t (by simp [ht]))⟩
      intro h
      obtain ⟨⟨x,y⟩,hxy,eq⟩ := List.mem_map.mp h
      change x^k = u^k at eq
      have eqx := pow_inj hk eq
      subst x
      obtain ⟨hu,_,e⟩ := (mem_pairs hk hl).mp (mem (u,v) (by simp))
      obtain ⟨_,_,w⟩ := (mem_pairs hk hl).mp (mem (u,y) (by simp [hxy]))
      have eqy := pow_inj hl (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hu) (w.trans e.symm))
      exact hs.1 (eqy ▸ hxy)
  exact aux _ (pairs_nodup _ _ _) (fun _ h => h)

private theorem count_pairs {l : Nat} (hk : 0 < k) (hl : 0 < l) (hn : 0 < n) :
    conv (power k) (power l) n = ((pairs k l n).length : Int) := by
  let ok := fun d => decide (power k d = 1 ∧ power l (n/d) = 1)
  have perm : ((divisors n).filter ok).Perm ((pairs k l n).map (fun t => t.1^k)) := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ (nodup_div n))
      (first_nodup hk hl)).mpr
    intro d
    simp only [List.mem_filter,ok,decide_eq_true_eq,mem_div hn,List.mem_map]
    constructor
    · rintro ⟨hd,e₁,e₂⟩
      have pos := Nat.pos_of_dvd_of_pos hd hn
      have qpos := Nat.div_pos (Nat.le_of_dvd hn hd) pos
      obtain ⟨u,hu,eu⟩ := (power_indicator k pos).1.mp e₁
      obtain ⟨v,hv,ev⟩ := (power_indicator l qpos).1.mp e₂
      exact ⟨(u,v), (mem_pairs hk hl).mpr
        ⟨hu,hv,by rw [←eu,←ev,Nat.mul_div_cancel' hd]⟩, eu.symm⟩
    · rintro ⟨⟨u,v⟩,h,rfl⟩
      obtain ⟨hu,hv,eq⟩ := (mem_pairs hk hl).mp h
      change u^k ∣ n ∧ power k (u^k) = 1 ∧ power l (n / u^k) = 1
      exact ⟨⟨v^l,eq.symm⟩, at_exact_power hu k, by
        rw [Nat.div_eq_of_eq_mul_right (Nat.pow_pos hu) eq.symm, at_exact_power hv]⟩
  have aux (s : List Nat) (mem : ∀ d ∈ s, d ∣ n) :
      (s.map (fun d => power k d * power l (n/d))).sum = ((s.filter ok).length : Int) := by
    induction s with
    | nil => rfl
    | cons d ds ih =>
      have hd := mem d (by simp)
      have pos := Nat.pos_of_dvd_of_pos hd hn
      have qpos := Nat.div_pos (Nat.le_of_dvd hn hd) pos
      rw [List.map_cons,List.sum_cons,ih (fun t ht => mem t (by simp [ht]))]
      rcases power_cases k pos with e|⟨e,_⟩ <;> rcases power_cases l qpos with h|⟨h,_⟩ <;>
        simp [ok,e,h] <;> omega
  rw [conv, aux _ (fun _ h => (mem_div hn).mp h), perm.length_eq, List.length_map]

theorem G_count (hn : 0 < n) : G n = ((pairs 2 3 n).length : Int) :=
  count_pairs (by decide) (by decide) hn

theorem H_count (hn : 0 < n) : H n = ((pairs 1 6 n).length : Int) := by
  have eq (d) (h : d ∈ divisors n) : ones d = power 1 d := by
    have hd := Nat.pos_of_dvd_of_pos ((mem_div hn).mp h) hn
    exact ((power_indicator 1 hd).1.mpr ⟨d,hd,by simp⟩).symm
  rw [←count_pairs (by decide : 0 < 1) (by decide : 0 < 6) hn, H, conv, conv]
  congr 1
  exact List.map_congr_left (fun d h => by rw [eq d h])

/-- The OEIS product formula at arbitrary positive arguments. -/
theorem closed_form (ha : IsA f) (hn : 0 < n) :
    f n = prodUp (fun e => if e%3 < 2 then (-1 : Int)^(e%3 + e%6) else 0) n n := by
  rw [A_unique ha hn]
  unfold A euler
  rw [show localA = (fun e => if e%3 < 2 then (-1 : Int)^(e%3 + e%6) else 0) from
    funext formula_local]

end DirichletLiouville

#print axioms DirichletLiouville.euler_multiplicative
#print axioms DirichletLiouville.omega_add
#print axioms DirichletLiouville.liouville_mul
#print axioms DirichletLiouville.liouville_power
#print axioms DirichletLiouville.power_indicator
#print axioms DirichletLiouville.conv_unique
#print axioms DirichletLiouville.conv_multiplicative
#print axioms DirichletLiouville.A_multiplicative
#print axioms DirichletLiouville.B_multiplicative
#print axioms DirichletLiouville.A_prime_power
#print axioms DirichletLiouville.B_prime_power
#print axioms DirichletLiouville.A_dirichlet
#print axioms DirichletLiouville.B_lambert
#print axioms DirichletLiouville.B_cube
#print axioms DirichletLiouville.A_unique
#print axioms DirichletLiouville.B_unique
#print axioms DirichletLiouville.A_eq_liouville_B
#print axioms DirichletLiouville.conjecture
#print axioms DirichletLiouville.pairs_spec
#print axioms DirichletLiouville.G_count
#print axioms DirichletLiouville.H_count
#print axioms DirichletLiouville.closed_form
