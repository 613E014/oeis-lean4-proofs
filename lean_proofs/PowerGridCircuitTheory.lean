import Std

/-!
# Rational resistive networks and winding numbers on a cycle

An orientation only fixes signs. The vertex and edge sets are independently
numbered, so parallel edges, loops and isolated vertices are allowed. KCL is
defined pointwise from incidence, with outward currents positive. The ring
results use normalized turns and the strict quarter-turn branch condition.
-/

namespace PowerGridCircuitTheory

abbrev Vec (n : Nat) := Fin n → Rat

/-- Sum over all the coordinates, including the empty case. -/
def total : {n : Nat} → Vec n → Rat
  | 0, _ => 0
  | n+1, f => f 0 + total (n := n) (fun i => f i.succ)

variable {n m : Nat}

private theorem total_congr {f g : Vec n} (h : ∀ i, f i = g i) :
    total f = total g := congrArg total (funext h)

private theorem total_add (f g : Vec n) :
    total (fun i => f i + g i) = total f + total g := by
  induction n with
  | zero => simp [total, Rat.add_zero]
  | succ n ih =>
    simp only [total, ih (fun i => f i.succ) (fun i => g i.succ)]
    grind

private theorem total_sub (f g : Vec n) :
    total (fun i => f i - g i) = total f - total g := by
  induction n with
  | zero => simp [total, Rat.sub_self]
  | succ n ih =>
    simp only [total, ih (fun i => f i.succ) (fun i => g i.succ)]
    grind

private theorem total_scale (c : Rat) (f : Vec n) :
    total (fun i => c * f i) = c * total f := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total, ih (fun i => f i.succ), Rat.mul_add]

private theorem total_const (n : Nat) (c : Rat) :
    total (n := n) (fun _ => c) = n * c := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total, ih, Rat.natCast_add, Rat.natCast_ofNat]
    grind

private theorem total_zero (n : Nat) : total (n := n) (fun _ => 0) = 0 := by
  simp [total_const]

private theorem total_swap (f : Fin n → Fin m → Rat) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  induction n with
  | zero => simp [total, total_zero]
  | succ n ih =>
    simpa only [total, total_add] using
      congrArg (total (f 0) + ·) (ih (fun i => f i.succ))

private theorem total_le {f g : Vec n} (h : ∀ i, f i ≤ g i) : total f ≤ total g := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have a := h 0
    have b := ih (f := fun i => f i.succ) (g := fun i => g i.succ) (fun i => h i.succ)
    simp only [total]
    grind

private theorem total_lt {f g : Vec n} (hn : 0 < n) (h : ∀ i, f i < g i) :
    total f < total g := by
  cases n with
  | zero => omega
  | succ n =>
    have a := h 0
    have b := total_le (f := fun i => f i.succ) (g := fun i => g i.succ)
      (fun i => Rat.le_of_lt (h i.succ))
    simp only [total]
    grind

private theorem total_nonneg {f : Vec n} (h : ∀ i, 0 ≤ f i) : 0 ≤ total f := by
  simpa only [total_zero] using total_le (f := fun _ => 0) h

private theorem total_zero_of_nonneg {f : Vec n} (h : ∀ i, 0 ≤ f i)
    (h0 : total f = 0) (i : Fin n) : f i = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have a := h 0
    have b := total_nonneg (f := fun j => f j.succ) (fun j => h j.succ)
    simp only [total] at h0
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · grind
    · exact ih (f := fun k => f k.succ) (fun k => h k.succ) (by grind) j

/-- One unit of injection at node a. -/
def spike (a : Fin n) : Vec n := fun i => if i = a then 1 else 0

private theorem total_spike (a : Fin n) (U : Vec n) :
    total (fun i => U i * spike a i) = U a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
    · simp [total, spike, Fin.succ_ne_zero, total_zero, Rat.add_zero]
    · simpa [total, spike, Ne.symm (Fin.succ_ne_zero j), Rat.zero_add] using
        ih j (fun i => U i.succ)

/-- Each edge carries a choice of reference direction. -/
structure Graph (n m : Nat) where
  tail : Fin m → Fin n
  head : Fin m → Fin n

/-- The column of the incidence matrix of the directed edge a → b. -/
def injection (a b : Fin n) : Vec n := fun i => spike a i - spike b i

private theorem eval_injection (a b : Fin n) (U : Vec n) :
    total (fun i => U i * injection a b i) = U a - U b := by
  calc
    _ = total (fun i => U i * spike a i - U i * spike b i) := by
      apply total_congr
      intro i
      unfold injection
      grind
    _ = _ := by rw [total_sub, total_spike, total_spike]

def divergence (G : Graph n m) (I : Vec m) : Vec n :=
  fun i => total (fun e => injection (G.tail e) (G.head e) i * I e)

def KCL (G : Graph n m) (s : Vec n) (I : Vec m) : Prop := divergence G I = s

def dropV (G : Graph n m) (U : Vec n) : Vec m := fun e => U (G.tail e) - U (G.head e)

def positive (R : Vec m) : Prop := ∀ e, 0 < R e

def induced (G : Graph n m) (R : Vec m) (U : Vec n) : Vec m :=
  fun e => dropV G U e / R e

def DC (G : Graph n m) (R : Vec m) (s : Vec n) (I : Vec m) : Prop :=
  KCL G s I ∧ ∃ U, I = induced G R U

def weighted (R I J : Vec m) : Rat := total (fun e => R e * I e * J e)

def power (R I : Vec m) : Rat := weighted R I I

variable {G : Graph n m} {R R' : Vec m} {I J : Vec m} {s : Vec n}

/-- Discrete integration by parts for the incidence matrix. -/
theorem summation_by_parts (G : Graph n m) (U : Vec n) (I : Vec m) :
    total (fun i => U i * divergence G I i) = total (fun e => dropV G U e * I e) := by
  unfold divergence
  simp only [← total_scale]
  rw [total_swap]
  apply total_congr
  intro e
  simp only [← Rat.mul_assoc]
  rw [show total (fun i => U i * injection (G.tail e) (G.head e) i * I e) =
    I e * total (fun i => U i * injection (G.tail e) (G.head e) i) from by
      rw [← total_scale]
      exact total_congr (fun _ => Rat.mul_comm _ _)]
  rw [eval_injection, Rat.mul_comm]
  rfl

/-- Balance is automatic even without a connectivity assumption. -/
theorem kcl_balanced (h : KCL G s I) : total s = 0 := by
  simpa [show divergence G I = s from h, dropV, Rat.sub_self, total_zero] using
    summation_by_parts G (fun _ => 1) I

private theorem weighted_induced (hR : positive R) (U : Vec n) (J : Vec m) :
    weighted R (induced G R U) J = total (fun i => U i * divergence G J i) := by
  rw [summation_by_parts]
  apply total_congr
  intro e
  unfold induced
  rw [Rat.mul_comm (R e), Rat.div_mul_cancel (Rat.ne_of_gt (hR e))]

/-- Tellegen's resistance-weighted orthogonality to every circulation. -/
theorem tellegen (hR : positive R) (U : Vec n) (hJ : KCL G (fun _ => 0) J) :
    weighted R (induced G R U) J = 0 := by
  rw [weighted_induced hR, show divergence G J = _ from hJ]
  simp [total_zero]


def difference (I J : Vec m) : Vec m := fun e => I e - J e

private theorem kcl_difference (hI : KCL G s I) (hJ : KCL G s J) :
    KCL G (fun _ => 0) (difference J I) := by
  unfold KCL at *
  funext i
  calc
    _ = divergence G J i - divergence G I i := by
      unfold divergence
      rw [← total_sub]
      apply total_congr
      intro e
      unfold difference
      grind
    _ = 0 := by rw [hJ, hI, Rat.sub_self]

private theorem square_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases Rat.nonneg_total x with h | h
  · exact Rat.mul_nonneg h h
  · have hx := Rat.mul_nonneg h h
    rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hx

private theorem term_nonneg (hR : positive R) (I : Vec m) (e : Fin m) :
    0 ≤ R e * I e * I e := by
  rw [Rat.mul_assoc]
  exact Rat.mul_nonneg (Rat.le_of_lt (hR e)) (square_nonneg _)

theorem power_nonneg (hR : positive R) (I : Vec m) : 0 ≤ power R I :=
  total_nonneg (term_nonneg hR I)

theorem power_eq_zero (hR : positive R) : power R I = 0 ↔ I = (fun _ => 0) := by
  constructor
  · intro h
    funext e
    have he := total_zero_of_nonneg (term_nonneg hR I) h e
    rw [Rat.mul_assoc, Rat.mul_eq_zero, Rat.mul_eq_zero] at he
    exact (he.resolve_left (Rat.ne_of_gt (hR e))).elim id id
  · intro h
    simp [power, weighted, h, total_zero]

/-- Thomson's identity, retaining the exact energy gap. -/
theorem thomson_identity (hR : positive R) (hI : DC G R s I) (hJ : KCL G s J) :
    power R J = power R I + power R (difference J I) := by
  obtain ⟨hi, U, rfl⟩ := hI
  have ho := tellegen hR U (kcl_difference hi hJ)
  let A := induced G R U
  let D := difference J A
  calc
    _ = power R A + power R D + 2 * weighted R A D := by
      unfold power weighted
      rw [← total_add, ← total_scale, ← total_add]
      apply total_congr
      intro e
      unfold D difference
      grind
    _ = _ := by rw [show weighted R A D = 0 from ho, Rat.mul_zero, Rat.add_zero]

theorem thomson_minimum (hR : positive R) (hI : DC G R s I) (hJ : KCL G s J) :
    power R I ≤ power R J := by
  rw [thomson_identity hR hI hJ]
  have h := power_nonneg hR (difference J I)
  grind

theorem thomson_strict (hR : positive R) (hI : DC G R s I) (hJ : KCL G s J)
    (hne : J ≠ I) : power R I < power R J := by
  have hD : difference J I ≠ (fun _ => 0) := by
    intro h
    apply hne
    funext e
    have he := congrFun h e
    unfold difference at he
    grind
  have hp := Rat.lt_of_le_of_ne (power_nonneg hR (difference J I))
    (Ne.symm (mt (power_eq_zero hR).mp hD))
  rw [thomson_identity hR hI hJ]
  grind

/-- Potentials can be nonunique, while all branch currents are unique. -/
theorem dc_unique (hR : positive R) (hI : DC G R s I) (hJ : DC G R s J) : I = J := by
  by_cases h : I = J
  · exact h
  · exact False.elim ((Rat.not_lt.mpr (thomson_minimum hR hI hJ.1))
      (thomson_strict hR hJ hI.1 h))

theorem power_mono (hle : ∀ e, R e ≤ R' e) (I : Vec m) :
    power R I ≤ power R' I := by
  apply total_le
  intro e
  rw [Rat.mul_assoc, Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right (hle e) (square_nonneg _)

/-- Rayleigh comparison for any fixed injection, using the new current as a
test in the original network. -/
theorem rayleigh_power (hR : positive R) (hle : ∀ e, R e ≤ R' e)
    (hI : DC G R s I) (hJ : DC G R' s J) : power R I ≤ power R' J :=
  Rat.le_trans (thomson_minimum hR hI hJ.1) (power_mono hle J)

/-- Terminal voltage drop for one ampere injected at a and withdrawn at b. -/
def EffectiveResistance (G : Graph n m) (R : Vec m) (a b : Fin n) (z : Rat) : Prop :=
  ∃ U, KCL G (injection a b) (induced G R U) ∧ z = U a - U b

variable {a b : Fin n} {z z' : Rat}

theorem effectiveResistance_iff_power (hR : positive R) :
    EffectiveResistance G R a b z ↔ ∃ I, DC G R (injection a b) I ∧ z = power R I := by
  have identity : ∀ U, KCL G (injection a b) (induced G R U) →
      power R (induced G R U) = U a - U b := by
    intro U h
    unfold KCL at h
    rw [power, weighted_induced hR, h, eval_injection]
  constructor
  · rintro ⟨U, h, rfl⟩
    exact ⟨_, ⟨h, U, rfl⟩, (identity U h).symm⟩
  · rintro ⟨I, ⟨h, U, rfl⟩, rfl⟩
    exact ⟨U, h, identity U h⟩

theorem effectiveResistance_unique (hR : positive R)
    (h : EffectiveResistance G R a b z) (h' : EffectiveResistance G R a b z') : z = z' := by
  obtain ⟨I, hi, rfl⟩ := (effectiveResistance_iff_power hR).mp h
  obtain ⟨J, hj, rfl⟩ := (effectiveResistance_iff_power hR).mp h'
  rw [dc_unique hR hi hj]

/-- Rayleigh monotonicity for the voltage-drop definition of effective resistance. -/
theorem rayleigh_monotonicity (hR : positive R) (hle : ∀ e, R e ≤ R' e)
    (h : EffectiveResistance G R a b z) (h' : EffectiveResistance G R' a b z') : z ≤ z' := by
  have hR' : positive R' := fun e => by
    have hp := hR e
    have hm := hle e
    grind
  obtain ⟨I, hi, rfl⟩ := (effectiveResistance_iff_power hR).mp h
  obtain ⟨J, hj, rfl⟩ := (effectiveResistance_iff_power hR').mp h'
  exact rayleigh_power hR hle hi hj


/-! ## Existence from KCL feasibility

A finite weighted orthogonal projection replaces matrix inversion. Degenerate
directions are harmless, so no choice of ground node or spanning tree is needed.
-/

private def subMul (x : Vec n) (c : Rat) (y : Vec n) : Vec n := fun i => x i - c * y i

private theorem induced_subMul (G : Graph n m) (R : Vec m) (U : Vec n) (c : Rat) (V : Vec n) :
    induced G R (subMul U c V) = subMul (induced G R U) c (induced G R V) := by
  funext e
  simp only [induced, dropV, subMul, Rat.div_def]
  grind

private theorem weighted_comm (R I J : Vec m) : weighted R I J = weighted R J I := by
  apply total_congr
  intro e
  grind

private theorem weighted_subMul (R I J K : Vec m) (c : Rat) :
    weighted R (subMul I c J) K = weighted R I K - c * weighted R J K := by
  unfold weighted
  rw [← total_scale, ← total_sub]
  apply total_congr
  intro e
  unfold subMul
  grind

private theorem weighted_subMul_right (R I J K : Vec m) (c : Rat) :
    weighted R I (subMul J c K) = weighted R I J - c * weighted R I K := by
  rw [weighted_comm, weighted_subMul, weighted_comm R J I, weighted_comm R K I]

private theorem projection_coeff (hR : positive R) (A I : Vec m) :
    weighted R A I / power R A * power R A = weighted R A I := by
  by_cases h : power R A = 0
  · rw [h, Rat.mul_zero, (power_eq_zero hR).mp h]
    simp [weighted, total_zero]
  · exact Rat.div_mul_cancel h

/-- Match all prescribed test currents by a potential. In the induction step
make the remaining tests orthogonal to the first and correct only along it. -/
private theorem project (hR : positive R) (I : Vec m) {k : Nat} (T : Fin k → Vec n) :
    ∃ U, ∀ i, weighted R (induced G R (T i)) (induced G R U) =
      weighted R (induced G R (T i)) I := by
  induction k with
  | zero => exact ⟨fun _ => 0, fun i => Fin.elim0 i⟩
  | succ k ih =>
    let V := T 0
    let A := induced G R V
    let c := fun i : Fin k => weighted R A (induced G R (T i.succ)) / power R A
    let B := fun i : Fin k => subMul (T i.succ) (c i) V
    have orth (i : Fin k) : weighted R (induced G R (B i)) A = 0 := by
      unfold B
      rw [induced_subMul, weighted_subMul, weighted_comm R _ A]
      change weighted R A (induced G R (T i.succ)) - c i * power R A = 0
      rw [show c i * power R A = _ from projection_coeff hR A (induced G R (T i.succ)),
          Rat.sub_self]
    obtain ⟨U, hU⟩ := ih B
    let d := weighted R A (induced G R U) / power R A - weighted R A I / power R A
    let W := subMul U d V
    have first : weighted R A (induced G R W) = weighted R A I := by
      unfold W
      rw [induced_subMul, weighted_subMul_right]
      change weighted R A (induced G R U) - d * power R A = _
      have h₁ := projection_coeff hR A (induced G R U)
      have h₂ := projection_coeff hR A I
      unfold d
      grind
    refine ⟨W, fun j => ?_⟩
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · exact first
    · have rest : weighted R (induced G R (B i)) (induced G R W) =
          weighted R (induced G R (B i)) I := by
        unfold W
        rw [induced_subMul G R U d V, weighted_subMul_right, show induced G R V = A from rfl,
            orth i, Rat.mul_zero, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero, hU]
      unfold B at rest
      rw [induced_subMul, weighted_subMul, weighted_subMul,
          show induced G R V = A from rfl, first] at rest
      grind

/-- Every feasible injection has a rational DC solution, including on
disconnected networks. Requiring total injection zero alone would be weaker. -/
theorem dc_exists_iff (hR : positive R) : (∃ I, DC G R s I) ↔ ∃ J, KCL G s J := by
  constructor
  · rintro ⟨I, h⟩
    exact ⟨I, h.1⟩
  · rintro ⟨J, hJ⟩
    obtain ⟨U, hU⟩ := project (G := G) hR J (spike (n := n))
    refine ⟨induced G R U, ?_, U, rfl⟩
    unfold KCL at *
    rw [← hJ]
    funext i
    have hi := hU i
    rw [weighted_induced hR, weighted_induced hR] at hi
    simpa only [Rat.mul_comm (spike i _), total_spike] using hi

theorem effectiveResistance_exists_iff (hR : positive R) :
    (∃ z, EffectiveResistance G R a b z) ↔ ∃ J, KCL G (injection a b) J := by
  rw [← dc_exists_iff hR]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨I, hi, _⟩ := (effectiveResistance_iff_power hR).mp hz
    exact ⟨I, hi⟩
  · rintro ⟨I, hi⟩
    exact ⟨_, (effectiveResistance_iff_power hR).mpr ⟨I, hi, rfl⟩⟩

/-- A feasible current minimizes dissipation exactly when it satisfies Ohm's law
for some potential. -/
theorem thomson_iff (hR : positive R) (hI : KCL G s I) :
    DC G R s I ↔ ∀ J, KCL G s J → power R I ≤ power R J := by
  constructor
  · exact fun h _ hj => thomson_minimum hR h hj
  · intro h
    obtain ⟨J, hJ⟩ := (dc_exists_iff hR).mpr ⟨I, hI⟩
    by_cases he : I = J
    · exact he.symm ▸ hJ
    · exact False.elim ((Rat.not_lt.mpr (h J hJ.1)) (thomson_strict hR hJ hI he))

/-- A single feasible unit flow suffices for both terminal resistances to exist
and be ordered. -/
theorem rayleigh_feasible (hR : positive R) (hle : ∀ e, R e ≤ R' e)
    (hf : ∃ J, KCL G (injection a b) J) :
    ∃ z z', EffectiveResistance G R a b z ∧ EffectiveResistance G R' a b z' ∧ z ≤ z' := by
  have hR' : positive R' := fun e => by
    have hp := hR e
    have hm := hle e
    grind
  obtain ⟨z, hz⟩ := (effectiveResistance_exists_iff hR).mpr hf
  obtain ⟨z', hz'⟩ := (effectiveResistance_exists_iff hR').mpr hf
  exact ⟨z, z', hz, hz', rayleigh_monotonicity hR hle hz hz'⟩

/-! ## Stable winding numbers of a lossless cycle -/

namespace Ring

/-- Open quarter-turn interval, so boundary angles are excluded. -/
def safe (x : Rat) : Prop := -(1/4 : Rat) < x ∧ x < 1/4

def stable (δ : Vec n) (q : Int) : Prop := total δ = (q : Rat) ∧ ∀ i, safe (δ i)

def attainable (n : Nat) (q : Int) : Prop := ∃ δ : Vec n, stable δ q

def uniform (n : Nat) (q : Int) : Vec n := fun _ => (q : Rat) / n

private theorem safe_iff (x : Rat) : safe x ↔ -1 < 4 * x ∧ 4 * x < 1 := by
  unfold safe
  rw [show -(1/4 : Rat) = (-1 : Rat)/4 by rw [Rat.div_def, Rat.div_def, Rat.neg_mul],
      Rat.div_lt_iff' (by decide), Rat.lt_div_iff' (by decide)]

private theorem bound_cast (q : Int) (n : Nat) :
    (4*q).natAbs < n ↔ -(n : Rat) < 4 * (q : Rat) ∧ 4 * (q : Rat) < n := by
  have lc := Rat.intCast_lt_intCast (a := -(n : Int)) (b := 4*q)
  have rc := Rat.intCast_lt_intCast (a := 4*q) (b := n)
  simp only [Rat.intCast_neg, Rat.intCast_natCast, Rat.intCast_mul, Rat.intCast_ofNat] at lc rc
  rw [lc, rc]
  omega

/-- Summing the strict line bounds and using loop closure. -/
theorem winding_bound {q : Int} {δ : Vec n} (hn : 3 ≤ n) (h : stable δ q) :
    (4*q).natAbs < n := by
  have hlo := total_lt (f := fun _ => -1) (g := fun i => 4 * δ i) (by omega)
    (fun i => ((safe_iff _).mp (h.2 i)).1)
  have hhi := total_lt (f := fun i => 4 * δ i) (g := fun _ => 1) (by omega)
    (fun i => ((safe_iff _).mp (h.2 i)).2)
  rw [total_const, Rat.mul_neg, Rat.mul_one, total_scale, h.1] at hlo
  rw [total_const, Rat.mul_one, total_scale, h.1] at hhi
  exact (bound_cast q n).mpr ⟨hlo, hhi⟩

/-- Every winding number strictly inside the bound is realized by a uniform twist. -/
theorem uniform_stable {q : Int} (hn : 3 ≤ n) (hq : (4*q).natAbs < n) :
    stable (uniform n q) q := by
  have hp : 0 < (n : Rat) := Rat.natCast_pos.mpr (by omega)
  have hc := (bound_cast q n).mp hq
  constructor
  · unfold uniform
    rw [total_const, Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt hp)]
  · intro i
    unfold uniform
    rw [safe_iff, show 4 * ((q : Rat) / n) = (4 * (q : Rat)) / n from
      (Rat.mul_assoc 4 (q : Rat) (n : Rat)⁻¹).symm,
      Rat.lt_div_iff hp, Rat.div_lt_iff hp, Rat.neg_mul, Rat.one_mul]
    exact hc

theorem attainable_iff {q : Int} (hn : 3 ≤ n) : attainable n q ↔ (4*q).natAbs < n :=
  ⟨fun ⟨_, h⟩ => winding_bound hn h, fun h => ⟨_, uniform_stable hn h⟩⟩

/-- A duplicate-free enumeration from -⌊(n-1)/4⌋ up to +⌊(n-1)/4⌋. -/
def windings (n : Nat) : List Int :=
  (List.range (2 * ((n - 1) / 4) + 1)).map (fun j : Nat => (j : Int) - ↑((n - 1) / 4))

theorem mem_windings {q : Int} (hn : 3 ≤ n) : q ∈ windings n ↔ attainable n q := by
  rw [attainable_iff hn, windings, List.mem_map]
  simp only [List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨(q + ↑((n - 1) / 4)).toNat, by omega, by omega⟩

theorem windings_nodup (n : Nat) : (windings n).Nodup := by
  unfold windings List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ List.pairwise_lt_range
  intro i j h
  omega

/-- Exact count, with an explicit witness list and membership specification. -/
theorem sharp_count (hn : 3 ≤ n) : (windings n).Nodup ∧
    (∀ q, q ∈ windings n ↔ attainable n q) ∧
    (windings n).length = 2 * ((n - 1) / 4) + 1 :=
  ⟨windings_nodup n, fun _ => mem_windings hn, by simp [windings]⟩

/-- The same number is an upper bound on every list of distinct stable windings. -/
theorem winding_count_le (hn : 3 ≤ n) (L : List Int) (hL : L.Nodup)
    (hs : ∀ q ∈ L, attainable n q) : L.length ≤ 2 * ((n - 1) / 4) + 1 := by
  rw [← (sharp_count hn).2.2]
  exact hL.length_le_of_subset (fun {_} h => (mem_windings hn).mpr (hs _ h))

end Ring


#print axioms summation_by_parts
#print axioms kcl_balanced
#print axioms tellegen
#print axioms power_nonneg
#print axioms power_eq_zero
#print axioms thomson_identity
#print axioms thomson_minimum
#print axioms thomson_strict
#print axioms dc_unique
#print axioms power_mono
#print axioms rayleigh_power
#print axioms effectiveResistance_iff_power
#print axioms effectiveResistance_unique
#print axioms rayleigh_monotonicity
#print axioms dc_exists_iff
#print axioms effectiveResistance_exists_iff
#print axioms thomson_iff
#print axioms rayleigh_feasible
#print axioms Ring.winding_bound
#print axioms Ring.uniform_stable
#print axioms Ring.attainable_iff
#print axioms Ring.mem_windings
#print axioms Ring.windings_nodup
#print axioms Ring.sharp_count
#print axioms Ring.winding_count_le

end PowerGridCircuitTheory
