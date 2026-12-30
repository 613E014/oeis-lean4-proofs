import Std

/-!
# Ideal buck, boost and inverting buck–boost converters

All voltages and currents are rational. V denotes positive load voltage,
hence the magnitude of the inverting output. In the ideal CCM model the
two switch intervals have constant inductor voltage. The mean inductor
current on each linear ramp is the midpoint of the two endpoint currents.
The critical boundary is where the valley current first reaches zero.
-/

namespace PowerConverter

inductive Mode where
  | buck
  | boost
  | buckBoost
  deriving DecidableEq, Repr

open Mode

structure Params where
  D : Rat
  Vg : Rat
  R : Rat
  L : Rat
  Ts : Rat
  duty : 0 < D
  duty_lt : D < 1
  source : 0 < Vg
  load : 0 < R
  inductance : 0 < L
  period : 0 < Ts

variable (p : Params) (m : Mode) {V I : Rat}

private theorem off_pos : 0 < 1-p.D := by have := p.duty_lt; grind only

private theorem zero_factor {x y : Rat} (hx : 0 < x) : x*y = 0 ↔ y = 0 := by
  rw [Rat.mul_eq_zero, or_iff_right (Rat.ne_of_gt hx)]

private theorem solve_eq {x y z : Rat} (hz : 0 < z) :
    z*x = y ↔ x = y/z := by
  constructor
  · intro h
    rw [← h, Rat.mul_comm z x, Rat.mul_div_cancel (Rat.ne_of_gt hz)]
  · intro h
    rw [h, Rat.mul_comm z _, Rat.div_mul_cancel (Rat.ne_of_gt hz)]

private theorem quotient_pos {x y : Rat} (hx : 0 < x) (hy : 0 < y) :
    0 < x/y := (Rat.lt_div_iff hy).mpr (by rw [Rat.zero_mul]; exact hx)

/-! ## Switch states, balance and ripple -/

def onV (m : Mode) (Vg V : Rat) : Rat :=
  match m with
  | buck => Vg - V
  | boost | buckBoost => Vg

def offV (m : Mode) (Vg V : Rat) : Rat :=
  match m with
  | boost => Vg - V
  | buck | buckBoost => -V

def onI (m : Mode) (R V I : Rat) : Rat :=
  match m with
  | buck => I - V/R
  | boost | buckBoost => -(V/R)

def offI (R V I : Rat) : Rat := I - V/R

def mean (D u v : Rat) := D*u + (1-D)*v

def avgV (m : Mode) (D Vg V : Rat) := mean D (onV m Vg V) (offV m Vg V)
def avgI (m : Mode) (D R V I : Rat) := mean D (onI m R V I) (offI R V I)

/-- The input and delivery fractions in the two averaged equations. -/
def alpha (m : Mode) (D : Rat) : Rat := match m with
  | boost => 1
  | buck | buckBoost => D

def beta (m : Mode) (D : Rat) : Rat := match m with
  | buck => 1
  | boost | buckBoost => 1-D

private theorem alpha_pos : 0 < alpha m p.D := by
  cases m <;> first | exact p.duty | exact (show (0:Rat) < 1 by decide)

private theorem beta_pos : 0 < beta m p.D := by
  cases m <;> first | exact off_pos p | exact (show (0:Rat) < 1 by decide)

theorem state_averages (D Vg R V I : Rat) :
    avgV m D Vg V = alpha m D * Vg - beta m D * V ∧
    avgI m D R V I = beta m D * I - V/R := by
  cases m <;> simp only [avgV, avgI, mean, onV, offV, onI, offI, alpha, beta] <;> grind only

/-- Net volt-seconds and amp-seconds over a complete period. -/
def Steady (p : Params) (m : Mode) (V I : Rat) : Prop :=
  p.Ts * avgV m p.D p.Vg V = 0 ∧ p.Ts * avgI m p.D p.R V I = 0

theorem balance_iff (V I : Rat) : Steady p m V I ↔
    beta m p.D * V = alpha m p.D * p.Vg ∧ p.R * beta m p.D * I = V := by
  obtain ⟨hv,hi⟩ := state_averages m p.D p.Vg p.R V I
  rw [Steady, zero_factor p.period, zero_factor p.period, hv, hi, Rat.mul_assoc, solve_eq p.load]
  grind only

def conversion (m : Mode) (D : Rat) := alpha m D / beta m D
def voltage (p : Params) (m : Mode) := (alpha m p.D * p.Vg) / beta m p.D
def current (p : Params) (m : Mode) := (alpha m p.D * p.Vg) / (p.R * (beta m p.D)^2)

private theorem rb_pos : 0 < p.R*(beta m p.D)^2 :=
  Rat.mul_pos p.load (Rat.pow_pos (beta_pos p m))

private theorem inductor_eq (h : Steady p m V I) :
    p.R * (beta m p.D)^2 * I = alpha m p.D * p.Vg := by
  obtain ⟨hv,hi⟩ := (balance_iff p m V I).mp h
  rw [show p.R * (beta m p.D)^2 * I = beta m p.D * (p.R*beta m p.D*I) by grind only,
      hi, hv]

theorem steady_iff (V I : Rat) :
    Steady p m V I ↔ V = voltage p m ∧ I = current p m := by
  rw [voltage, current, ← solve_eq (beta_pos p m), ← solve_eq (rb_pos p m)]
  constructor
  · exact fun h => ⟨((balance_iff p m V I).mp h).1, inductor_eq p m h⟩
  · rintro ⟨hv,hi⟩
    refine (balance_iff p m V I).mpr ⟨hv,?_⟩
    have eq : beta m p.D * (p.R * beta m p.D * I - V) = 0 := by
      rw [show beta m p.D * (p.R * beta m p.D * I - V) =
        p.R * (beta m p.D)^2 * I - beta m p.D * V by grind only, hi, hv, Rat.sub_self]
    have := (zero_factor (beta_pos p m)).mp eq
    grind only

theorem steady_exists : Steady p m (voltage p m) (current p m) :=
  (steady_iff p m _ _).mpr ⟨rfl,rfl⟩

theorem steady_positive (h : Steady p m V I) : 0 < V ∧ 0 < I := by
  obtain ⟨rfl,rfl⟩ := (steady_iff p m V I).mp h
  have hp := Rat.mul_pos (alpha_pos p m) p.source
  exact ⟨quotient_pos hp (beta_pos p m),quotient_pos hp (rb_pos p m)⟩

theorem conversion_ratio (h : Steady p m V I) : V / p.Vg = conversion m p.D := by
  have hv := ((balance_iff p m V I).mp h).1
  rw [conversion, ← solve_eq (beta_pos p m), Rat.div_def, ← Rat.mul_assoc, hv,
      Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt p.source), Rat.mul_one]

def ripple (p : Params) (m : Mode) (V : Rat) :=
  p.D*p.Ts*onV m p.Vg V / p.L

def fall (p : Params) (m : Mode) (V : Rat) :=
  (1-p.D)*p.Ts*(-offV m p.Vg V) / p.L

theorem rise_eq_fall (h : Steady p m V I) : ripple p m V = fall p m V := by
  have hv := (zero_factor p.period).mp h.1
  unfold avgV mean at hv
  unfold ripple fall
  have := congrArg (fun z => z*p.Ts) hv
  grind only


/-- Output/input gain, average inductor current and peak-to-peak ripple. -/
theorem buck_formulas (h : Steady p buck V I) :
    V / p.Vg = p.D ∧ I = p.D*p.Vg/p.R ∧
      ripple p buck V = p.D*(1-p.D)*p.Vg*p.Ts/p.L := by
  have ratio := conversion_ratio p buck h
  have he := ((steady_iff p buck _ _).mp h).2
  have hv := ((balance_iff p buck _ _).mp h).1
  simp only [conversion, current, alpha, beta, Rat.one_mul, show (1:Rat)^2 = 1 by decide,
    Rat.mul_one] at ratio he hv
  rw [← solve_eq (show (0:Rat)<1 by decide), Rat.one_mul] at ratio
  refine ⟨ratio,he,?_⟩
  simp only [ripple, onV, hv]
  grind only

theorem boost_formulas (h : Steady p boost V I) :
    V / p.Vg = 1/(1-p.D) ∧ I = p.Vg/(p.R*(1-p.D)^2) ∧
      ripple p boost V = p.D*p.Vg*p.Ts/p.L := by
  refine ⟨conversion_ratio p boost h,?_,?_⟩
  · simpa only [current, alpha, beta, Rat.one_mul] using ((steady_iff p boost _ _).mp h).2
  · simp only [ripple, onV]; grind only

theorem buckBoost_formulas (h : Steady p buckBoost V I) :
    V / p.Vg = p.D/(1-p.D) ∧ I = p.D*p.Vg/(p.R*(1-p.D)^2) ∧
      ripple p buckBoost V = p.D*p.Vg*p.Ts/p.L := by
  refine ⟨conversion_ratio p buckBoost h, ((steady_iff p buckBoost _ _).mp h).2, ?_⟩
  simp only [ripple, onV]; grind only

theorem ripple_pos (h : Steady p m V I) : 0 < ripple p m V := by
  have hv := Rat.mul_pos (Rat.mul_pos p.duty p.source) p.period
  cases m with
  | buck =>
    rw [(buck_formulas p h).2.2]
    exact quotient_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos p.duty (off_pos p))
      p.source) p.period) p.inductance
  | boost => rw [(boost_formulas p h).2.2]; exact quotient_pos hv p.inductance
  | buckBoost => rw [(buckBoost_formulas p h).2.2]; exact quotient_pos hv p.inductance

/-! ## Critical conduction -/

def K (p : Params) := 2*p.L/(p.R*p.Ts)

def critical (m : Mode) (D : Rat) : Rat := match m with
  | buck => 1-D
  | boost => D*(1-D)^2
  | buckBoost => (1-D)^2

def CCM (p : Params) (m : Mode) (V I : Rat) := ripple p m V / 2 < I

theorem critical_pos : 0 < critical m p.D := by
  cases m with
  | buck => exact off_pos p
  | boost => exact Rat.mul_pos p.duty (Rat.pow_pos (off_pos p))
  | buckBoost => exact Rat.pow_pos (off_pos p)

theorem K_pos : 0 < K p :=
  quotient_pos (Rat.mul_pos (by decide) p.inductance) (Rat.mul_pos p.load p.period)

private theorem ripple_product (h : Steady p m V I) :
    p.D * onV m p.Vg V = critical m p.D * (p.R*I) := by
  have hv := ((balance_iff p m _ _).mp h).1
  have hi := inductor_eq p m h
  cases m <;> simp only [alpha, beta, onV, critical, Rat.one_mul,
    show (1:Rat)^2 = 1 by decide, Rat.mul_one] at hv hi ⊢ <;> grind only

/-- The common identity controls all three comparisons, including equality. -/
theorem critical_identity (h : Steady p m V I) :
    K p * (ripple p m V / 2) = critical m p.D * I := by
  have hr := Rat.div_mul_cancel (a := ripple p m V) (b := 2) (by decide)
  have hl : ripple p m V * p.L = p.D * p.Ts * onV m p.Vg V :=
    Rat.div_mul_cancel (Rat.ne_of_gt p.inductance)
  have hk : K p * (p.R * p.Ts) = 2*p.L :=
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos p.load p.period))
  have he : (p.R*p.Ts)*(K p * (ripple p m V / 2) - critical m p.D*I) = 0 := by
    calc
      _ = (K p * (p.R*p.Ts)) * (ripple p m V / 2) - p.Ts * (critical m p.D * (p.R*I)) := by
        grind only
      _ = (ripple p m V / 2 * 2) * p.L - p.Ts * (p.D * onV m p.Vg V) := by
        rw [hk, ripple_product p m h]; grind only
      _ = 0 := by rw [hr,hl]; grind only
  have := (zero_factor (Rat.mul_pos p.load p.period)).mp he
  grind only

theorem ccm_iff (h : Steady p m V I) : CCM p m V I ↔ critical m p.D < K p := by
  rw [CCM, ← Rat.mul_lt_mul_left (K_pos p), critical_identity p m h,
    Rat.mul_lt_mul_right (steady_positive p m h).2]

theorem boundary_iff (h : Steady p m V I) :
    I = ripple p m V / 2 ↔ K p = critical m p.D := by
  have hi := (steady_positive p m h).2
  have he := critical_identity p m h
  constructor
  · intro hx
    rw [← hx] at he
    have h1 : I * (K p - critical m p.D) = 0 := by grind only
    have := (zero_factor hi).mp h1
    grind only
  · intro hx
    rw [← hx] at he
    have h1 : K p * (I - ripple p m V / 2) = 0 := by grind only
    have := (zero_factor (K_pos p)).mp h1
    grind only

/-- Below this threshold, the CCM extrapolation would require negative valley current. -/
theorem below_iff (h : Steady p m V I) :
    I < ripple p m V / 2 ↔ K p < critical m p.D := by
  rw [← Rat.mul_lt_mul_left (K_pos p), critical_identity p m h,
    Rat.mul_lt_mul_right (steady_positive p m h).2]

theorem buck_ccm (h : Steady p buck V I) : CCM p buck V I ↔ 1-p.D < K p :=
  ccm_iff p buck h

theorem boost_ccm (h : Steady p boost V I) :
    CCM p boost V I ↔ p.D*(1-p.D)^2 < K p := ccm_iff p boost h

theorem buckBoost_ccm (h : Steady p buckBoost V I) :
    CCM p buckBoost V I ↔ (1-p.D)^2 < K p := ccm_iff p buckBoost h

theorem boost_gap (D : Rat) :
    4 - 27*critical boost D = (1-3*D)^2*(4-3*D) := by
  simp only [critical]; grind only

theorem boost_max {D : Rat} (hu : D < 1) :
    critical boost D ≤ 4/27 ∧ (critical boost D = 4/27 ↔ D = 1/3) := by
  have hp : 0 < 4-3*D := by grind only
  have hs : 0 ≤ (1-3*D)^2 := Lean.Grind.OrderedRing.sq_nonneg
  have hle := Rat.mul_nonneg hs (Rat.le_of_lt hp)
  rw [← boost_gap] at hle
  have h1 : (4/27 : Rat)*27 = 4 := Rat.div_mul_cancel (by decide)
  constructor
  · apply Rat.le_of_mul_le_mul_right _ (show (0:Rat)<27 by decide)
    rw [h1]; grind only
  · constructor
    · intro h
      have e : (1-3*D)^2*(4-3*D) = 0 := by
        rw [← boost_gap,h]; decide +kernel
      rw [Rat.mul_comm, zero_factor hp, Rat.pow_succ, Rat.pow_one, Rat.mul_eq_zero] at e
      rw [← solve_eq (show (0:Rat)<3 by decide)]
      grind only
    · intro h; rw [h]; decide +kernel

theorem boost_attained :
    0 < (1/3 : Rat) ∧ (1/3 : Rat) < 1 ∧ critical boost (1/3) = 4/27 := by
  decide +kernel


theorem boost_all_duties (k : Rat) :
    (∀ D : Rat, 0 < D → D < 1 → critical boost D < k) ↔ 4/27 < k := by
  constructor
  · intro h
    obtain ⟨hl,hu,he⟩ := boost_attained
    rw [← he]
    exact h _ hl hu
  · intro h D _ hu
    have := (boost_max hu).1
    grind only

/-! ## Averaged small-signal control-to-output transfer function

C is the output capacitance. The duty perturbation is d, the inductor
current perturbation is i, and the load voltage perturbation is v.
We retain exact bilinear remainders before extracting the first variation.
-/

/-- Change in inductor voltage from the off state to the on state. -/
def forcing (m : Mode) (Vg V : Rat) : Rat := onV m Vg V - offV m Vg V

/-- Negative slope of the delivery fraction as duty ratio increases. -/
def gamma (m : Mode) : Rat := match m with
  | buck => 0
  | boost | buckBoost => 1

theorem first_variation (D Vg R V I d v i : Rat) :
    avgV m (D+d) Vg (V+v) - avgV m D Vg V =
      forcing m Vg V*d - beta m D*v + gamma m*d*v ∧
    avgI m (D+d) R (V+v) (I+i) - avgI m D R V I =
      beta m D*i - v/R - gamma m*I*d - gamma m*d*i := by
  cases m <;>
    simp only [avgV, avgI, mean, forcing, beta, gamma, onV, offV, onI, offI, Rat.div_def] <;>
    grind only

theorem forcing_eq (h : Steady p m V I) :
    beta m p.D * forcing m p.Vg V = p.Vg := by
  have hv := ((balance_iff p m V I).mp h).1
  cases m <;> simp only [forcing, onV, offV, alpha, beta] at hv ⊢ <;> grind only

def Linearized (p : Params) (m : Mode) (V I C s d i v : Rat) : Prop :=
  p.L*s*i + beta m p.D*v = forcing m p.Vg V*d ∧
  beta m p.D*i = (C*s + 1/p.R)*v + gamma m*I*d

def numerator (p : Params) (m : Mode) (V I s : Rat) : Rat :=
  beta m p.D * forcing m p.Vg V - gamma m*I*p.L*s

def denominator (p : Params) (m : Mode) (C s : Rat) : Rat :=
  p.L*s*(C*s + 1/p.R) + (beta m p.D)^2

/-- Eliminate the perturbation current in both directions, without
dividing by the transfer denominator. -/
theorem transfer_iff (V I C s d v : Rat) :
    (∃ i, Linearized p m V I C s d i v) ↔
      denominator p m C s * v = numerator p m V I s * d := by
  let B := beta m p.D
  let rhs := (C*s + 1/p.R)*v + gamma m*I*d
  have aux (i : Rat) (hi : B*i = rhs) :
      B * (p.L*s*i + B*v - forcing m p.Vg V*d) =
        denominator p m C s * v - numerator p m V I s * d := by
    calc
      _ = p.L*s*(B*i)+B^2*v-B*forcing m p.Vg V*d := by grind only
      _ = _ := by rw [hi]; unfold rhs denominator numerator B; grind only
  constructor
  · rintro ⟨i, h₁, h₂⟩
    have e := aux i h₂
    change p.L*s*i + B*v = _ at h₁
    rw [h₁, Rat.sub_self, Rat.mul_zero] at e
    grind only
  · intro eq
    let i := rhs/B
    have hi : B*i = rhs := (solve_eq (beta_pos p m)).mpr rfl
    refine ⟨i,?_,hi⟩
    have e := aux i hi
    rw [eq, Rat.sub_self] at e
    have h := (zero_factor (beta_pos p m)).mp e
    change p.L*s*i + B*v = _
    grind only

theorem denominator_pos {C s : Rat} (hc : 0 < C) (hs : 0 ≤ s) :
    0 < denominator p m C s := by
  have h₁ := Rat.mul_nonneg (Rat.le_of_lt p.inductance) hs
  have h₂ := Rat.add_nonneg (Rat.mul_nonneg (Rat.le_of_lt hc) hs)
    (Rat.le_of_lt (quotient_pos (show (0:Rat)<1 by decide) p.load))
  have := Rat.mul_nonneg h₁ h₂
  have := Rat.pow_pos (n := 2) (beta_pos p m)
  unfold denominator
  grind only

def transfer (p : Params) (m : Mode) (V I C s : Rat) :=
  numerator p m V I s / denominator p m C s

theorem transfer_gain {C s : Rat} (hc : 0 < C) (hs : 0 ≤ s) (V I d v : Rat) :
    (∃ i, Linearized p m V I C s d i v) ↔ v = transfer p m V I C s * d := by
  rw [transfer_iff, solve_eq (denominator_pos p m hc hs), transfer, Rat.div_def, Rat.div_def]
  grind only

/-- The complex denominator evaluated at x+i y, written in rational coordinates. -/
def DenRoot (p : Params) (m : Mode) (C x y : Rat) : Prop :=
  denominator p m C x - p.L*C*y^2 = 0 ∧
  p.L * (2*C*x + 1/p.R) * y = 0

theorem no_rhp_pole {C x : Rat} (hc : 0 < C) (hx : 0 ≤ x) (y : Rat) :
    ¬ DenRoot p m C x y := by
  rintro ⟨hr,hi⟩
  have h₁ := Rat.mul_nonneg (Rat.le_of_lt (Rat.mul_pos (show (0:Rat)<2 by decide) hc)) hx
  have h₂ := quotient_pos (show (0:Rat)<1 by decide) p.load
  have hp : 0 < 2*C*x + 1/p.R := by grind only
  have hy := (zero_factor (Rat.mul_pos p.inductance hp)).mp hi
  rw [hy, show (0:Rat)^2 = 0 by decide, Rat.mul_zero] at hr
  have := denominator_pos p m hc hx
  grind only


/-- A genuine open right-half-plane zero at x+i y. -/
def RHPZero (p : Params) (m : Mode) (V I C x y : Rat) : Prop :=
  0 < x ∧ numerator p m V I x = 0 ∧ gamma m*I*p.L*y = 0 ∧ ¬ DenRoot p m C x y

theorem buck_numerator (h : Steady p buck V I) (s : Rat) :
    numerator p buck V I s = p.Vg := by
  rw [numerator, forcing_eq p buck h, gamma]
  grind only

theorem buck_no_rhp_zero (h : Steady p buck V I) (C x y : Rat) :
    ¬ RHPZero p buck V I C x y := by
  intro hz
  have he := hz.2.1
  rw [buck_numerator p h] at he
  exact Rat.ne_of_gt p.source he

/-- The following candidate is used only when the output is disconnected
from the inductor during the on interval (boost and buck–boost). -/
def zeroFreq (p : Params) (m : Mode) := p.R*(beta m p.D)^2 / (alpha m p.D*p.L)

private theorem zero_pos : 0 < zeroFreq p m :=
  quotient_pos (rb_pos p m) (Rat.mul_pos (alpha_pos p m) p.inductance)

private theorem zero_scale (h : Steady p m V I) : I*p.L*zeroFreq p m = p.Vg := by
  have he : alpha m p.D*p.L * zeroFreq p m = p.R*(beta m p.D)^2 :=
    (solve_eq (Rat.mul_pos (alpha_pos p m) p.inductance)).mpr rfl
  have eq : alpha m p.D * (I*p.L*zeroFreq p m - p.Vg) = 0 := by
    calc
      _ = (alpha m p.D*p.L*zeroFreq p m)*I - alpha m p.D*p.Vg := by grind only
      _ = _ := by rw [he, inductor_eq p m h, Rat.sub_self]
  have := (zero_factor (alpha_pos p m)).mp eq
  grind only

theorem numerator_factor (h : Steady p m V I) (hg : gamma m = 1) (s : Rat) :
    numerator p m V I s = I*p.L*(zeroFreq p m-s) := by
  have := zero_scale p m h
  rw [numerator,forcing_eq p m h,hg]
  grind only

theorem rhp_zero_iff (h : Steady p m V I) (hg : gamma m = 1)
    {C : Rat} (hc : 0 < C) (x y : Rat) :
    RHPZero p m V I C x y ↔ x = zeroFreq p m ∧ y = 0 := by
  have hp := Rat.mul_pos (steady_positive p m h).2 p.inductance
  unfold RHPZero
  rw [numerator_factor p m h hg, hg, Rat.one_mul, zero_factor hp, zero_factor hp]
  constructor
  · rintro ⟨_,he,hy,_⟩
    exact ⟨by grind only,hy⟩
  · rintro ⟨rfl,rfl⟩
    have hx := zero_pos p m
    exact ⟨hx,Rat.sub_self,rfl,no_rhp_pole p m hc (Rat.le_of_lt hx) 0⟩

theorem boost_rhp_zero (h : Steady p boost V I) {C : Rat} (hc : 0 < C) :
    0 < p.R*(1-p.D)^2/p.L ∧
    RHPZero p boost V I C (p.R*(1-p.D)^2/p.L) 0 ∧
    ∀ x y, RHPZero p boost V I C x y ↔ x = p.R*(1-p.D)^2/p.L ∧ y = 0 := by
  have e : zeroFreq p boost = p.R*(1-p.D)^2/p.L := by
    simp only [zeroFreq,beta,alpha,Rat.one_mul]
  rw [← e]
  have z := rhp_zero_iff p boost h rfl hc
  exact ⟨zero_pos p boost,(z _ _).mpr ⟨rfl,rfl⟩,z⟩

theorem buckBoost_rhp_zero (h : Steady p buckBoost V I) {C : Rat} (hc : 0 < C) :
    0 < p.R*(1-p.D)^2/(p.D*p.L) ∧
    RHPZero p buckBoost V I C (p.R*(1-p.D)^2/(p.D*p.L)) 0 ∧
    ∀ x y, RHPZero p buckBoost V I C x y ↔ x = p.R*(1-p.D)^2/(p.D*p.L) ∧ y = 0 := by
  have z := rhp_zero_iff p buckBoost h rfl hc
  exact ⟨zero_pos p buckBoost,(z _ _).mpr ⟨rfl,rfl⟩,z⟩

/-- The real-axis transfer changes sign strictly across the zero. -/
theorem transfer_sign (h : Steady p m V I) (hg : gamma m = 1)
    {C s : Rat} (hc : 0 < C) (hs : 0 ≤ s) :
    (0 < transfer p m V I C s ↔ s < zeroFreq p m) ∧
    (transfer p m V I C s = 0 ↔ s = zeroFreq p m) ∧
    (transfer p m V I C s < 0 ↔ zeroFreq p m < s) := by
  have hp := Rat.mul_pos (steady_positive p m h).2 p.inductance
  have hd := denominator_pos p m hc hs
  rw [transfer, numerator_factor p m h hg, Rat.lt_div_iff hd, Rat.div_lt_iff hd,
    Rat.zero_mul, Rat.mul_pos_iff_of_pos_left hp, Rat.mul_neg_iff_of_pos_left hp,
    Rat.div_def, Rat.mul_comm _ (denominator p m C s)⁻¹, zero_factor (Rat.inv_pos.mpr hd),
    zero_factor hp]
  grind only


#print axioms state_averages
#print axioms balance_iff
#print axioms steady_iff
#print axioms steady_exists
#print axioms steady_positive
#print axioms conversion_ratio
#print axioms rise_eq_fall
#print axioms buck_formulas
#print axioms boost_formulas
#print axioms buckBoost_formulas
#print axioms ripple_pos
#print axioms critical_pos
#print axioms K_pos
#print axioms critical_identity
#print axioms ccm_iff
#print axioms boundary_iff
#print axioms below_iff
#print axioms buck_ccm
#print axioms boost_ccm
#print axioms buckBoost_ccm
#print axioms boost_gap
#print axioms boost_max
#print axioms boost_attained
#print axioms boost_all_duties
#print axioms first_variation
#print axioms forcing_eq
#print axioms transfer_iff
#print axioms denominator_pos
#print axioms transfer_gain
#print axioms no_rhp_pole
#print axioms buck_numerator
#print axioms buck_no_rhp_zero
#print axioms numerator_factor
#print axioms rhp_zero_iff
#print axioms boost_rhp_zero
#print axioms buckBoost_rhp_zero
#print axioms transfer_sign

end PowerConverter

