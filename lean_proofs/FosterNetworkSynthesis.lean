import PowerGridCircuitTheory

/-!
# Foster's first theorem for finite resistive networks

Each edge is given an arbitrary reference direction. Connectivity is expressed
by undirected walks to one root. The weighted orthogonal projection preserves
divergence and has image the potential-induced currents. Its diagonal entries
are effective resistance divided by edge resistance. Factoring through the
vertices computes the trace by exchanging two finite sums.
-/
namespace Foster

open PowerGridCircuitTheory

variable {n m : Nat}

/-- A walk to a fixed root may traverse an edge in either direction. -/
inductive Walk (G : Graph n m) (r : Fin n) : Fin n → Prop where
  | stop : Walk G r r
  | forward (e : Fin m) : Walk G r (G.head e) → Walk G r (G.tail e)
  | backward (e : Fin m) : Walk G r (G.tail e) → Walk G r (G.head e)

def Connected (G : Graph n m) : Prop := ∃ r, ∀ i, Walk G r i

def edgeInjection (G : Graph n m) (e : Fin m) := injection (G.tail e) (G.head e)

/-- The diagonal of the edge projection in the standard basis is the
quantity summed by Foster. -/
def trace (P : Vec m → Vec m) := total (fun e => P (spike e) e)

/-- An operator that sends every current to the potential-induced current
of the same divergence. -/
def Projection (G : Graph n m) (R : Vec m) (P : Vec m → Vec m) : Prop :=
  ∀ I, DC G R (divergence G I) (P I)

def combine (I : Vec m) (c : Rat) (J : Vec m) : Vec m := fun e => I e + c * J e

private theorem sum_add (I J : Vec m) :
    total (fun e => I e + J e) = total I + total J := by
  induction m with
  | zero => simp [total, Rat.add_zero]
  | succ m ih =>
    simp only [total, ih (fun i => I i.succ) (fun i => J i.succ)]
    grind only

private theorem sum_scale (c : Rat) (I : Vec m) :
    total (fun e => c * I e) = c * total I := by
  induction m with
  | zero => simp [total]
  | succ m ih => simp only [total, ih (fun i => I i.succ), Rat.mul_add]

private theorem sum_sub (I J : Vec m) :
    total (fun e => I e - J e) = total I - total J := by
  induction m with
  | zero => simp [total, Rat.sub_self]
  | succ m ih =>
    simp only [total, ih (fun i => I i.succ) (fun i => J i.succ)]
    grind only

private theorem sum_const (m : Nat) (c : Rat) : total (n := m) (fun _ => c) = m * c := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    simp only [total, ih, Rat.natCast_add, Rat.natCast_ofNat]
    grind only

private theorem sum_swap (f : Fin n → Fin m → Rat) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  induction n with
  | zero => simp [total, sum_const]
  | succ n ih =>
    simpa only [total, sum_add] using
      congrArg (total (f 0) + ·) (ih (fun i => f i.succ))

private theorem sum_spike (a : Fin m) (I : Vec m) :
    total (fun i => I i * spike a i) = I a := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
    · simp [total, spike, Fin.succ_ne_zero, sum_const, Rat.add_zero]
    · simpa [total, spike, Ne.symm (Fin.succ_ne_zero j), Rat.zero_add] using
        ih j (fun i => I i.succ)

variable {G : Graph n m} {R : Vec m} {P : Vec m → Vec m}

private theorem divergence_spike (G : Graph n m) (e : Fin m) :
    divergence G (spike e) = edgeInjection G e := by
  funext i
  exact sum_spike e (fun f => edgeInjection G f i)

private theorem divergence_combine (G : Graph n m) (I : Vec m) (c : Rat) (J : Vec m) :
    divergence G (combine I c J) = combine (divergence G I) c (divergence G J) := by
  funext i
  unfold divergence combine
  rw [← sum_scale, ← sum_add]
  apply congrArg total
  funext e
  grind only

private theorem induced_combine (G : Graph n m) (R : Vec m) (U : Vec n) (c : Rat) (V : Vec n) :
    induced G R (combine U c V) = combine (induced G R U) c (induced G R V) := by
  funext e
  simp only [induced, combine, dropV, Rat.div_def]
  grind only

/-- Route a single unit of current along a walk to the root. -/
theorem walk_feasible {r i : Fin n} (w : Walk G r i) :
    ∃ I, KCL G (injection i r) I := by
  induction w with
  | stop =>
    refine ⟨fun _ => 0, ?_⟩
    funext j
    simp [divergence, injection, sum_const, Rat.sub_self]
  | forward e _ ih =>
    obtain ⟨I, hi⟩ := ih
    refine ⟨combine I 1 (spike e), ?_⟩
    unfold KCL at *
    rw [divergence_combine, hi, divergence_spike]
    funext j
    simp only [combine, edgeInjection, injection]
    grind only
  | backward e _ ih =>
    obtain ⟨I, hi⟩ := ih
    refine ⟨combine I (-1) (spike e), ?_⟩
    unfold KCL at *
    rw [divergence_combine, hi, divergence_spike]
    funext j
    simp only [combine, edgeInjection, injection]
    grind only

theorem projection_exists (G : Graph n m) (hR : positive R) : ∃ P, Projection G R P := by
  have h (I : Vec m) := (dc_exists_iff (G := G) (s := divergence G I) hR).mpr ⟨I, rfl⟩
  exact ⟨fun I => Classical.choose (h I), fun I => Classical.choose_spec (h I)⟩

theorem projection_linear (hR : positive R) (hp : Projection G R P)
    (I : Vec m) (c : Rat) (J : Vec m) : P (combine I c J) = combine (P I) c (P J) := by
  apply dc_unique hR (hp _)
  obtain ⟨hi, U, hu⟩ := hp I
  obtain ⟨hj, V, hv⟩ := hp J
  unfold KCL at hi hj
  constructor
  · rw [KCL, divergence_combine, divergence_combine, hi, hj]
  · exact ⟨combine U c V, by rw [induced_combine, hu, hv]⟩

theorem projection_fixed (hR : positive R) (hp : Projection G R P) (U : Vec n) :
    P (induced G R U) = induced G R U :=
  dc_unique hR (hp _) ⟨rfl, U, rfl⟩

theorem projection_idempotent (hR : positive R) (hp : Projection G R P) (I : Vec m) :
    P (P I) = P I := by
  obtain ⟨U, hu⟩ := (hp I).2
  rw [hu, projection_fixed hR hp]

theorem projection_orthogonal (hR : positive R) (hp : Projection G R P) (I : Vec m) (U : Vec n) :
    weighted R (induced G R U) (difference I (P I)) = 0 := by
  apply tellegen hR
  have hd : difference I (P I) = combine I (-1) (P I) := by
    funext e
    unfold difference combine
    grind only
  have hi := (hp I).1
  unfold KCL at *
  rw [hd, divergence_combine, hi]
  funext i
  unfold combine
  grind only

/-- The projected unit edge current is Ohmic. Its voltage drop on the
same edge is the effective resistance between the endpoints. -/
theorem diagonal_resistance (hR : positive R) (hp : Projection G R P) (e : Fin m) :
    EffectiveResistance G R (G.tail e) (G.head e) (P (spike e) e * R e) := by
  obtain ⟨hk, U, hu⟩ := hp (spike e)
  rw [hu, divergence_spike] at hk
  refine ⟨U, hk, ?_⟩
  rw [hu]
  exact Rat.div_mul_cancel (Rat.ne_of_gt (hR e))

theorem diagonal_entry (hR : positive R) (hp : Projection G R P) {e : Fin m} {z : Rat}
    (hz : EffectiveResistance G R (G.tail e) (G.head e) z) :
    P (spike e) e = z / R e := by
  rw [effectiveResistance_unique hR hz (diagonal_resistance hR hp e)]
  exact (Rat.mul_div_cancel (Rat.ne_of_gt (hR e))).symm

/-- Column i of the grounded solution map carries one unit from i to r. -/
def Grounded (G : Graph n m) (R : Vec m) (r : Fin n) (C : Fin n → Vec m) : Prop :=
  ∀ i, DC G R (injection i r) (C i)

theorem grounded_exists {r : Fin n} (h : ∀ i, Walk G r i) (hR : positive R) :
    ∃ C, Grounded G R r C := by
  have hh (i : Fin n) := (dc_exists_iff hR).mpr (walk_feasible (h i))
  exact ⟨fun i => Classical.choose (hh i), fun i => Classical.choose_spec (hh i)⟩

/-- Factor the projection as C D, where D is incidence. Subtracting the
two endpoint solutions cancels the ground current. -/
theorem projection_column (hR : positive R) (hp : Projection G R P)
    {r : Fin n} {C : Fin n → Vec m} (hc : Grounded G R r C) (e : Fin m) :
    P (spike e) = combine (C (G.tail e)) (-1) (C (G.head e)) := by
  apply dc_unique hR (hp _)
  obtain ⟨ht, U, hu⟩ := hc (G.tail e)
  obtain ⟨hh, V, hv⟩ := hc (G.head e)
  unfold KCL at ht hh
  constructor
  · rw [KCL, divergence_combine, ht, hh, divergence_spike]
    funext i
    simp only [combine, injection, edgeInjection]
    grind only
  · exact ⟨combine U (-1) V, by rw [induced_combine, hu, hv]⟩

private theorem diagonal_factor (hR : positive R) (hp : Projection G R P)
    {r : Fin n} {C : Fin n → Vec m} (hc : Grounded G R r C) (e : Fin m) :
    P (spike e) e = total (fun i => edgeInjection G e i * C i e) := by
  rw [projection_column hR hp hc]
  calc
    _ = total (fun i => C i e * spike (G.tail e) i) -
        total (fun i => C i e * spike (G.head e) i) := by
      rw [sum_spike, sum_spike]
      unfold combine
      grind only
    _ = _ := by
      rw [← sum_sub]
      apply congrArg total
      funext i
      unfold edgeInjection injection
      grind only

private theorem grounded_trace (r : Fin n) :
    total (fun i => injection i r i) = (n : Rat) - 1 := by
  have hs : total (spike r) = 1 := by
    simpa only [Rat.one_mul] using sum_spike r (fun _ => 1)
  have hd (i : Fin n) : injection i r i = 1 - spike r i := by
    simp [injection, spike]
  simp only [hd]
  rw [sum_sub (fun _ => 1) (spike r), hs, sum_const, Rat.mul_one]

/-- Finite cyclicity of the trace gives tr(C D) = tr(D C).
The grounded columns of D C are the vectors eᵢ − eᵣ. -/
theorem projection_trace (hg : Connected G) (hR : positive R) (hp : Projection G R P) :
    trace P = (n : Rat) - 1 := by
  obtain ⟨r, hw⟩ := hg
  obtain ⟨C, hc⟩ := grounded_exists hw hR
  calc
    _ = total (fun e => total (fun i => edgeInjection G e i * C i e)) :=
      congrArg total (funext (diagonal_factor hR hp hc))
    _ = total (fun i => divergence G (C i) i) :=
      sum_swap (fun e i => edgeInjection G e i * C i e)
    _ = total (fun i => injection i r i) := by
      apply congrArg total
      funext i
      exact congrFun (hc i).1 i
    _ = _ := grounded_trace r

/-- Foster's first theorem, with effective resistances specified by their
unit-current terminal voltage drops. Loops and parallel edges are allowed. -/
theorem foster_first (hg : Connected G) (hR : positive R) {z : Vec m}
    (hz : ∀ e, EffectiveResistance G R (G.tail e) (G.head e) (z e)) :
    total (fun e => z e / R e) = (n : Rat) - 1 := by
  obtain ⟨P, hp⟩ := projection_exists G hR
  rw [← projection_trace hg hR hp]
  exact congrArg total (funext fun e => (diagonal_entry hR hp (hz e)).symm)

/-- The required edge resistances always exist under these assumptions. -/
theorem foster_first_exists (hg : Connected G) (hR : positive R) :
    ∃ z : Vec m, (∀ e, EffectiveResistance G R (G.tail e) (G.head e) (z e)) ∧
      total (fun e => z e / R e) = (n : Rat) - 1 := by
  obtain ⟨P, hp⟩ := projection_exists G hR
  exact ⟨fun e => P (spike e) e * R e, diagonal_resistance hR hp,
    foster_first hg hR (diagonal_resistance hR hp)⟩

#print axioms walk_feasible
#print axioms projection_exists
#print axioms projection_linear
#print axioms projection_fixed
#print axioms projection_idempotent
#print axioms projection_orthogonal
#print axioms diagonal_resistance
#print axioms diagonal_entry
#print axioms grounded_exists
#print axioms projection_column
#print axioms projection_trace
#print axioms foster_first
#print axioms foster_first_exists

end Foster

/-! ## Positive-real rational impedances

All tests use rational coordinates. Uniform lower bounds on each bounded
part of a half-plane prevent poles even at irrational coordinates.
-/
namespace Impedance

private theorem sqnn (x : Rat) : 0 ≤ x^2 := by
  rcases Rat.nonneg_total x with hx | hx
  · exact Rat.pow_nonneg hx
  · rw [show x^2 = (-x)^2 by grind only]
    exact Rat.pow_nonneg hx

private theorem multle {a b c d : Rat} (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : 0 ≤ c) (hcd : c ≤ d) : a*c ≤ b*d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hcd ha)
    (Rat.mul_le_mul_of_nonneg_right hab (Rat.le_trans hc hcd))

private theorem sqle {x y : Rat} (hx : 0 ≤ x) (hy : x ≤ y) : x^2 ≤ y^2 := by
  rw [Rat.pow_succ, Rat.pow_one, Rat.pow_succ, Rat.pow_one]
  exact multle hx hy hx hy

private theorem unit_gap {g : Rat} (hg : 0 < g) :
    ∃ d : Rat, 0 < d ∧ d^2 < g := by
  let d := g / (1+g)
  have hp : 0 < 1+g := by grind only
  have hd : 0 < d := (Rat.lt_div_iff hp).mpr (by grind only)
  have h1 : d < 1 := (Rat.div_lt_iff hp).mpr (by grind only)
  have h2 : d < g := by
    apply (Rat.div_lt_iff hp).mpr
    rw [Rat.mul_add, Rat.mul_one]
    have := Rat.mul_pos hg hg
    grind only
  have h3 := Rat.mul_lt_mul_of_pos_right h1 hd
  rw [Rat.one_mul] at h3
  refine ⟨d, hd, ?_⟩
  rw [Rat.pow_succ, Rat.pow_one]
  grind only

/-- A rational square approximates any positive rational from below.
The proof crosses the target on a rational grid with bounded square gaps. -/
theorem square_approx {t ε : Rat} (ht : 0 < t) (he : 0 < ε) :
    ∃ w : Rat, 0 ≤ t-w^2 ∧ t-w^2 < ε := by
  let D := 2*(t+1)+ε
  have hD : 1 < D := by unfold D; grind only
  have hD' : 0 < D := by grind only
  let h := ε / D
  have hp : 0 < h := (Rat.lt_div_iff hD').mpr (by grind only)
  have hid : h * D = ε := Rat.div_mul_cancel (Rat.ne_of_gt hD')
  have hh : h < ε := by
    have := Rat.mul_lt_mul_of_pos_left hD he
    apply (Rat.div_lt_iff hD').mpr
    rwa [Rat.mul_one] at this
  have hop (w : Rat) (hw : w^2 < t) : (w+h)^2 < w^2 + ε := by
    have hw' : w < t+1 := by
      have := sqnn (w-1)
      rw [show (w-1)^2 = w^2 - 2*w + 1 by grind only] at this
      grind only
    have h2 : 2*w+h < D := by unfold D; grind only
    have h3 := Rat.mul_lt_mul_of_pos_left h2 hp
    rw [hid] at h3
    rw [show (w+h)^2 = w^2 + h*(2*w+h) by grind only]
    grind only
  apply Classical.byContradiction
  intro hno
  have below (n : Nat) : ((n : Rat)*h)^2 < t := by
    induction n with
    | zero => simpa [Rat.pow_succ] using ht
    | succ n ih =>
      have hbad : ε ≤ t-((n : Rat)*h)^2 := by
        apply Rat.not_lt.mp
        exact fun hb => hno ⟨_, by grind only, hb⟩
      have hstep := hop _ ih
      rw [Rat.natCast_add, Rat.natCast_ofNat, Rat.add_mul, Rat.one_mul]
      grind only
  let q := (t+1)/h
  have hc : q ≤ (q.ceil.toNat : Rat) := by
    apply Rat.le_trans Rat.le_ceil
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
    omega
  have hfin : t+1 ≤ (q.ceil.toNat : Rat)*h := by
    have := Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt hp)
    rw [show q*h = t+1 from Rat.div_mul_cancel (Rat.ne_of_gt hp)] at this
    exact this
  have hw := below q.ceil.toNat
  have hs := sqle (show 0 ≤ t+1 by grind only) hfin
  have := sqnn t
  rw [show (t+1)^2 = t^2 + 2*t + 1 by grind only] at hs
  grind only

/-- The discriminant test remains necessary when the argument of the
quadratic is restricted to squares of rational frequencies. -/
theorem even_quartic_test {a b c : Rat} (ha : 0 < a) (hb : 0 < b) :
    (∀ w : Rat, 0 ≤ a*(w^2)^2 - c*w^2 + b) ↔ c ≤ 0 ∨ c^2 ≤ 4*a*b := by
  have hp : 0 < 4*a := by grind only
  have hd : 0 < 2*a := by grind only
  have hid (w : Rat) : 4*a*(a*(w^2)^2 - c*w^2 + b) =
      (c-2*a*w^2)^2 + (4*a*b-c^2) := by grind only
  constructor
  · intro h
    by_cases hc : c ≤ 0
    · exact .inl hc
    right
    apply Rat.not_lt.mp
    intro hg
    obtain ⟨d, hpos, hsmall⟩ := unit_gap ((Rat.lt_iff_sub_pos _ _).mp hg)
    have ht : 0 < c/(2*a) := (Rat.lt_div_iff hd).mpr (by grind only)
    have he : 0 < d/(2*a) := (Rat.lt_div_iff hd).mpr (by grind only)
    obtain ⟨w, h1, h2⟩ := square_approx ht he
    have heq : (c/(2*a)-w^2)*(2*a) = c-2*a*w^2 := by
      have := Rat.div_mul_cancel (a := c) (Rat.ne_of_gt hd)
      grind only
    have h3 := Rat.mul_nonneg h1 (Rat.le_of_lt hd)
    have h4 := (Rat.lt_div_iff hd).mp h2
    rw [heq] at h3 h4
    have h5 := sqle h3 (Rat.le_of_lt h4)
    have h6 := Rat.mul_nonneg (Rat.le_of_lt hp) (h w)
    rw [hid] at h6
    grind only
  · rintro (hc | hc) w
    · have h1 := Rat.mul_nonneg (Rat.le_of_lt ha) (sqnn (w^2))
      have h2 := Rat.mul_le_mul_of_nonneg_right hc (sqnn w)
      rw [Rat.zero_mul] at h2
      grind only
    · apply Rat.le_of_mul_le_mul_left _ hp
      rw [Rat.mul_zero, hid]
      exact Rat.add_nonneg (sqnn _) ((Rat.le_iff_sub_nonneg _ _).mp hc)

structure C where
  re : Rat
  im : Rat

def C.add (z w : C) : C := ⟨z.re+w.re, z.im+w.im⟩
def C.mul (z w : C) : C := ⟨z.re*w.re-z.im*w.im, z.re*w.im+z.im*w.re⟩
def C.conj (z : C) : C := ⟨z.re, -z.im⟩
def C.sq (z : C) : Rat := z.re^2 + z.im^2
def C.pair (z w : C) : Rat := z.re*w.re + z.im*w.im

private theorem C.nn (z : C) : 0 ≤ z.sq := Rat.add_nonneg (sqnn _) (sqnn _)

private theorem C.sq_mul (z w : C) : (z.mul w).sq = z.sq*w.sq := by
  simp only [C.sq, C.mul]; grind only

private theorem C.pair_comm (z w : C) : z.pair w = w.pair z := by
  unfold C.pair; grind only

theorem hermitian_sum (z w : C) :
    (z.mul w.conj).add (z.conj.mul w) = ⟨2*z.pair w, 0⟩ := by
  simp only [C.mul, C.conj, C.add, C.pair, C.mk.injEq]; grind only

/-- Real part of z/w at a regular point. -/
def realPart (z w : C) : Rat := (z.mul w.conj).re / w.sq

theorem realPart_nonneg {z w : C} (h : 0 < w.sq) :
    0 ≤ realPart z w ↔ 0 ≤ z.pair w := by
  have he : (z.mul w.conj).re = z.pair w := by
    simp only [C.mul, C.conj, C.pair]; grind only
  rw [realPart, he, ← Rat.not_lt, Rat.div_lt_iff h, Rat.zero_mul, Rat.not_lt]

/-- Polynomial expressions with real rational coefficients. -/
inductive Poly where
  | const (a : Rat)
  | s
  | add (p q : Poly)
  | mul (p q : Poly)

def Poly.eval (z : C) : Poly → C
  | .const a => ⟨a,0⟩
  | .s => z
  | .add p q => (p.eval z).add (q.eval z)
  | .mul p q => (p.eval z).mul (q.eval z)

structure Z where
  num : Poly
  den : Poly

def series (A B : Z) : Z :=
  ⟨.add (.mul A.num B.den) (.mul B.num A.den), .mul A.den B.den⟩

def invert (A : Z) : Z := ⟨A.den, A.num⟩

/-- AB/(A+B) in product-over-sum form. -/
def parallel (A B : Z) : Z := invert (series (invert A) (invert B))

def mag (P : Poly) (z : C) := (P.eval z).sq
def margin (A : Z) (z : C) := (A.num.eval z).pair (A.den.eval z)
def jw (w : Rat) : C := ⟨0,w⟩

/-- Strictly positive lower bound on each bounded portion of Re s ≥ x.
All coordinates and bounds are rational. -/
def Lower (x : Rat) (f : C → Rat) : Prop :=
  ∀ M : Rat, ∃ δ : Rat, 0 < δ ∧ ∀ z : C, x ≤ z.re → z.sq ≤ M → δ ≤ f z

/-- Testing a uniform positive distance from zero on each bounded box
also detects a zero whose coordinates are irrational. -/
def Hurwitz (P : Poly) := Lower 0 (mag P)

def Axis (A : Z) := ∀ w : Rat, 0 ≤ margin A (jw w)
def StrictAxis (A : Z) := ∀ w : Rat, 0 < margin A (jw w)
def PR (A : Z) := Hurwitz A.den ∧ Axis A
def StrictPR (A : Z) := Hurwitz A.den ∧ StrictAxis A

private theorem lower_pos {x : Rat} {f : C → Rat} (h : Lower x f)
    (z : C) (hz : x ≤ z.re) : 0 < f z := by
  obtain ⟨_, hp, hlo⟩ := h z.sq
  have := hlo z hz Rat.le_refl
  grind only

private theorem lower_mul {x : Rat} {f g : C → Rat} (hf : Lower x f) (hg : Lower x g) :
    Lower x (fun z => f z * g z) := by
  intro M
  obtain ⟨a, ha, hf⟩ := hf M
  obtain ⟨b, hb, hg⟩ := hg M
  exact ⟨a*b, Rat.mul_pos ha hb, fun z h k =>
    multle (Rat.le_of_lt ha) (hf z h k) (Rat.le_of_lt hb) (hg z h k)⟩

private theorem lower_mono {x : Rat} {f g : C → Rat} (hf : Lower x f)
    (h : ∀ z, x ≤ z.re → f z ≤ g z) : Lower x g := by
  intro M
  obtain ⟨a, ha, hf⟩ := hf M
  exact ⟨a, ha, fun z hz hm => Rat.le_trans (hf z hz hm) (h z hz)⟩

private theorem lower_const {c : Rat} (x : Rat) (hc : 0 < c) :
    Lower x (fun _ => c) := fun _ => ⟨c, hc, fun _ _ _ => Rat.le_refl⟩

private theorem lower_poly_mul {x : Rat} {P Q : Poly}
    (hP : Lower x (mag P)) (hQ : Lower x (mag Q)) : Lower x (mag (.mul P Q)) := by
  apply lower_mono (lower_mul hP hQ)
  intro z _
  simp only [mag, Poly.eval, C.sq_mul]
  exact Rat.le_refl

theorem pr_iff_realPart (A : Z) : PR A ↔ Hurwitz A.den ∧
    ∀ w, 0 ≤ realPart (A.num.eval (jw w)) (A.den.eval (jw w)) := by
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨h, fun w => (realPart_nonneg (lower_pos h (jw w) Rat.le_refl)).mpr (hp w)⟩
  · rintro ⟨h, hp⟩
    exact ⟨h, fun w => (realPart_nonneg (lower_pos h (jw w) Rat.le_refl)).mp (hp w)⟩

theorem strictPR_iff_realPart (A : Z) : StrictPR A ↔ Hurwitz A.den ∧
    ∀ w, 0 < realPart (A.num.eval (jw w)) (A.den.eval (jw w)) := by
  have e (h : Hurwitz A.den) (w : Rat) :
      0 < realPart (A.num.eval (jw w)) (A.den.eval (jw w)) ↔ 0 < margin A (jw w) := by
    have hp : 0 < (A.den.eval (jw w)).sq := lower_pos h (jw w) Rat.le_refl
    rw [realPart, Rat.lt_div_iff hp, Rat.zero_mul]
    simp only [margin, C.mul, C.conj, C.pair]
    rw [Rat.mul_neg, Rat.sub_eq_add_neg, Rat.neg_neg]
  exact ⟨fun h => ⟨h.1,fun w => (e h.1 w).mpr (h.2 w)⟩,
    fun h => ⟨h.1,fun w => (e h.1 w).mp (h.2 w)⟩⟩

private theorem series_margin (A B : Z) (z : C) :
    margin (series A B) z = margin A z * mag B.den z + margin B z * mag A.den z := by
  simp only [margin, series, mag, Poly.eval, C.pair, C.add, C.mul, C.sq]
  grind only

private theorem invert_margin (A : Z) (z : C) :
    margin (invert A) z = margin A z := C.pair_comm _ _

theorem axis_series {A B : Z} (ha : Axis A) (hb : Axis B) : Axis (series A B) := by
  intro w
  rw [series_margin]
  exact Rat.add_nonneg (Rat.mul_nonneg (ha w) (C.nn _)) (Rat.mul_nonneg (hb w) (C.nn _))

theorem axis_invert {A : Z} (h : Axis A) : Axis (invert A) := by
  intro w
  rw [invert_margin]
  exact h w

theorem axis_parallel {A B : Z} (ha : Axis A) (hb : Axis B) : Axis (parallel A B) :=
  axis_invert (axis_series (axis_invert ha) (axis_invert hb))

theorem pr_series {A B : Z} (ha : PR A) (hb : PR B) : PR (series A B) :=
  ⟨lower_poly_mul ha.1 hb.1, axis_series ha.2 hb.2⟩

theorem pr_invert_iff {A : Z} (ha : PR A) : PR (invert A) ↔ Hurwitz A.num :=
  ⟨fun h => h.1, fun h => ⟨h, axis_invert ha.2⟩⟩

theorem pr_parallel_iff {A B : Z} (ha : PR A) (hb : PR B) :
    PR (parallel A B) ↔ Hurwitz (parallel A B).den :=
  ⟨fun h => h.1, fun h => ⟨h, axis_parallel ha.2 hb.2⟩⟩

private theorem pos_sum {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a+b := by grind only

private theorem mag_pos {A : Z} {z : C} (h : 0 < margin A z) : 0 < mag A.den z := by
  have he : mag A.num z * mag A.den z =
      (margin A z)^2 + ((A.num.eval z).mul (A.den.eval z).conj).im^2 := by
    simp only [mag, margin, C.mul, C.pair, C.conj, C.sq]
    grind only
  have hp : 0 < mag A.num z * mag A.den z := by
    rw [he]
    have := Rat.pow_pos (n := 2) h
    have := sqnn ((A.num.eval z).mul (A.den.eval z).conj).im
    grind only
  rw [← Rat.mul_zero (mag A.num z)] at hp
  exact Rat.lt_of_mul_lt_mul_left hp (C.nn _)

private theorem strictAxis_series {A B : Z} (ha : StrictAxis A) (hb : StrictAxis B) :
    StrictAxis (series A B) := by
  intro w
  rw [series_margin]
  exact pos_sum (Rat.mul_pos (ha w) (mag_pos (hb w))) (Rat.mul_pos (hb w) (mag_pos (ha w)))

private theorem strictAxis_invert {A : Z} (ha : StrictAxis A) : StrictAxis (invert A) := by
  intro w
  rw [invert_margin]
  exact ha w

theorem strictPR_series {A B : Z} (ha : StrictPR A) (hb : StrictPR B) :
    StrictPR (series A B) :=
  ⟨lower_poly_mul ha.1 hb.1, strictAxis_series ha.2 hb.2⟩

theorem strictPR_invert_iff {A : Z} (ha : StrictPR A) :
    StrictPR (invert A) ↔ Hurwitz A.num :=
  ⟨fun h => h.1, fun h => ⟨h, strictAxis_invert ha.2⟩⟩

theorem strictPR_parallel_iff {A B : Z} (ha : StrictPR A) (hb : StrictPR B) :
    StrictPR (parallel A B) ↔ Hurwitz (parallel A B).den :=
  ⟨fun h => h.1, fun h => ⟨h, strictAxis_invert
    (strictAxis_series (strictAxis_invert ha.2) (strictAxis_invert hb.2))⟩⟩

private def oneMinusS : Z := ⟨.add (.const 1) (.mul (.const (-1)) .s), .const 1⟩

private theorem oneMinusS_strict : StrictPR oneMinusS := by
  unfold oneMinusS
  constructor
  · intro _
    refine ⟨1, by decide, fun z _ _ => ?_⟩
    simp only [mag, Poly.eval, C.sq]
    decide +kernel
  · intro w
    simp only [margin, Poly.eval, jw, C.add, C.mul, C.pair]
    grind only

/-- The axis margin of 1-s is one, but its inverse has a pole at s=1. -/
theorem axis_inversion_obstruction : ∃ A, StrictPR A ∧ ¬ PR (invert A) := by
  refine ⟨oneMinusS, oneMinusS_strict, fun h => ?_⟩
  have hp := lower_pos h.1 ⟨1,0⟩ (by exact Rat.le_of_lt (show (0:Rat) < 1 by decide))
  revert hp
  decide +kernel

/-- A stronger condition bounds both magnitudes and the real-part
numerator away from zero locally on the indicated half-plane. -/
def PositiveOn (x : Rat) (A : Z) : Prop :=
  Lower x (mag A.num) ∧ Lower x (mag A.den) ∧ Lower x (margin A)

def StrongPR (A : Z) := PositiveOn 0 A

/-- This form allows ideal lossless elements to have boundary poles. -/
def Passive (A : Z) := Axis A ∧ ∀ x : Rat, 0 < x → PositiveOn x A

private theorem mag_bounded (P : Poly) (M : Rat) :
    ∃ U : Rat, 0 < U ∧ ∀ z : C, z.sq ≤ M → mag P z ≤ U := by
  induction P with
  | const c =>
    have := C.nn ⟨c,0⟩
    exact ⟨(C.mk c 0).sq+1, by grind only, fun _ _ => by
      simp only [mag, Poly.eval]; grind only⟩
  | s =>
    refine ⟨M^2+2, by have := sqnn M; grind only, ?_⟩
    intro z hz
    have := sqnn (M-1)
    have := sqnn M
    rw [show (M-1)^2 = M^2-2*M+1 by grind only] at *
    change z.sq ≤ M^2+2
    grind only
  | mul P Q ih jh =>
    obtain ⟨a,ha,h⟩ := ih
    obtain ⟨b,hb,k⟩ := jh
    refine ⟨a*b,Rat.mul_pos ha hb,fun z hz => ?_⟩
    rw [mag, Poly.eval, C.sq_mul]
    exact multle (C.nn _) (h z hz) (C.nn _) (k z hz)
  | add P Q ih jh =>
    obtain ⟨a,ha,h⟩ := ih
    obtain ⟨b,hb,k⟩ := jh
    refine ⟨2*(a+b),by grind only,fun z hz => ?_⟩
    have identity : mag (.add P Q) z =
        2*(mag P z+mag Q z) - (((P.eval z).re-(Q.eval z).re)^2 +
          ((P.eval z).im-(Q.eval z).im)^2) := by
      simp only [mag, C.sq, Poly.eval, C.add]; grind only
    rw [identity]
    have := h z hz
    have := k z hz
    have := sqnn ((P.eval z).re-(Q.eval z).re)
    have := sqnn ((P.eval z).im-(Q.eval z).im)
    grind only

private theorem lower_den {x : Rat} {A : Z} (h : Lower x (margin A)) :
    Lower x (mag A.den) := by
  intro M
  obtain ⟨δ,hd,k⟩ := h M
  obtain ⟨U,hu,up⟩ := mag_bounded A.num M
  have hs : 0 < δ^2 := Rat.pow_pos hd
  refine ⟨δ^2/U,(Rat.lt_div_iff hu).mpr (by grind only),fun z hx hz => ?_⟩
  apply Rat.le_of_mul_le_mul_right _ hu
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hu),Rat.mul_comm _ U]
  have he : mag A.num z * mag A.den z =
      (margin A z)^2 + ((A.num.eval z).mul (A.den.eval z).conj).im^2 := by
    simp only [mag, margin, C.mul, C.pair, C.conj, C.sq]; grind only
  have h₁ := sqle (Rat.le_of_lt hd) (k z hx hz)
  have h₂ := Rat.mul_le_mul_of_nonneg_right (up z hz) (show 0 ≤ mag A.den z from C.nn _)
  rw [he] at h₂
  have := sqnn ((A.num.eval z).mul (A.den.eval z).conj).im
  grind only

/-- A positive bound on the single real-part numerator already prevents
both poles and zeros on the indicated half-plane. -/
theorem positiveOn_iff {x : Rat} {A : Z} : PositiveOn x A ↔ Lower x (margin A) := by
  refine ⟨fun h => h.2.2,fun h => ⟨?_,lower_den h,h⟩⟩
  apply lower_den (A := invert A)
  exact lower_mono h (fun z _ => by rw [invert_margin]; exact Rat.le_refl)

private theorem positive_invert {x : Rat} {A : Z} (ha : PositiveOn x A) :
    PositiveOn x (invert A) := by
  refine ⟨ha.2.1, ha.1, lower_mono ha.2.2 ?_⟩
  intro z _
  rw [invert_margin]
  exact Rat.le_refl

/-- The norm of the series numerator has a positive lower bound whenever
both input margins do. This also controls the parallel denominator. -/
theorem series_norm_bound (A B : Z) (z : C) :
    4 * (margin A z * margin B z) ≤ mag (series A B).num z := by
  let U := (A.num.eval z).mul (B.den.eval z).conj
  let V := (B.num.eval z).conj.mul (A.den.eval z)
  have he : mag (series A B).num z =
      4 * (margin A z * margin B z) + ((U.re-V.re)^2 + (U.im-V.im)^2) := by
    simp only [mag, margin, U, V, series, Poly.eval, C.add, C.mul, C.conj, C.sq, C.pair]
    grind only
  rw [he]
  have := sqnn (U.re-V.re)
  have := sqnn (U.im-V.im)
  grind only

private theorem positive_series {x : Rat} {A B : Z} (ha : PositiveOn x A)
    (hb : PositiveOn x B) : PositiveOn x (series A B) := by
  refine ⟨?_, lower_poly_mul ha.2.1 hb.2.1, ?_⟩
  · exact lower_mono (lower_mul (lower_const x (show (0:Rat) < 4 by decide))
      (lower_mul ha.2.2 hb.2.2)) (fun z _ => series_norm_bound A B z)
  · apply lower_mono (lower_mul ha.2.2 hb.2.1)
    intro z hz
    rw [series_margin]
    have := lower_pos (lower_mul hb.2.2 ha.2.1) z hz
    grind only

theorem strongPR_series {A B : Z} (ha : StrongPR A) (hb : StrongPR B) :
    StrongPR (series A B) := positive_series ha hb

theorem strongPR_invert {A : Z} (ha : StrongPR A) : StrongPR (invert A) :=
  positive_invert ha

theorem strongPR_parallel {A B : Z} (ha : StrongPR A) (hb : StrongPR B) :
    StrongPR (parallel A B) :=
  strongPR_invert (strongPR_series (strongPR_invert ha) (strongPR_invert hb))

theorem strongPR_strict {A : Z} (ha : StrongPR A) : StrictPR A :=
  ⟨ha.2.1, fun w => lower_pos ha.2.2 (jw w) Rat.le_refl⟩

theorem passive_series {A B : Z} (ha : Passive A) (hb : Passive B) :
    Passive (series A B) :=
  ⟨axis_series ha.1 hb.1, fun x hx => positive_series (ha.2 x hx) (hb.2 x hx)⟩

theorem passive_invert {A : Z} (ha : Passive A) : Passive (invert A) :=
  ⟨axis_invert ha.1, fun x hx => positive_invert (ha.2 x hx)⟩

theorem passive_parallel {A B : Z} (ha : Passive A) (hb : Passive B) :
    Passive (parallel A B) :=
  passive_invert (passive_series (passive_invert ha) (passive_invert hb))

def resistor (r : Rat) : Z := ⟨.const r, .const 1⟩
def inductor (l : Rat) : Z := ⟨.mul (.const l) .s, .const 1⟩
def capacitor (c : Rat) : Z := invert (inductor c)

private theorem const_mag {r : Rat} (hr : 0 < r) (x : Rat) : Lower x (mag (.const r)) := by
  apply lower_mono (lower_const x (Rat.pow_pos (n := 2) hr))
  intro z _
  simp only [mag, Poly.eval, C.sq]
  have := sqnn 0
  grind only

private theorem res_pos {r : Rat} (hr : 0 < r) (x : Rat) :
    PositiveOn x (resistor r) := by
  refine ⟨const_mag hr x, const_mag (show (0:Rat) < 1 by decide) x,
    lower_mono (lower_const x hr) ?_⟩
  intro z _
  simp only [margin, resistor, Poly.eval, C.pair]
  grind only

theorem resistor_strong {r : Rat} (hr : 0 < r) : StrongPR (resistor r) := res_pos hr 0

/-- Putting 1-s in parallel with 1 gives (1-s)/(2-s), with a pole at s=2. -/
theorem axis_parallel_obstruction :
    ∃ A B, StrictPR A ∧ StrictPR B ∧ ¬ PR (parallel A B) := by
  refine ⟨oneMinusS, resistor 1, oneMinusS_strict, strongPR_strict (resistor_strong (by decide)),
    fun h => ?_⟩
  have hp := lower_pos h.1 ⟨2,0⟩ (by exact Rat.le_of_lt (show (0:Rat) < 2 by decide))
  revert hp
  decide +kernel

theorem resistor_passive {r : Rat} (hr : 0 < r) : Passive (resistor r) :=
  ⟨fun w => Rat.le_of_lt ((strongPR_strict (resistor_strong hr)).2 w), fun x _ => res_pos hr x⟩

theorem inductor_passive {l : Rat} (hl : 0 < l) : Passive (inductor l) := by
  constructor
  · intro w
    simp only [margin, inductor, Poly.eval, C.mul, C.pair, jw]
    grind only
  · intro x hx
    have hs : Lower x (mag .s) := by
      apply lower_mono (lower_const x (Rat.pow_pos (n := 2) hx))
      intro z hz
      simp only [mag, Poly.eval, C.sq]
      have := sqnn z.im
      have := sqle (Rat.le_of_lt hx) hz
      grind only
    refine ⟨lower_poly_mul (const_mag hl x) hs, const_mag (show (0:Rat) < 1 by decide) x,
      lower_mono (lower_const x (Rat.mul_pos hl hx)) ?_⟩
    intro z hz
    simp only [margin, inductor, Poly.eval, C.mul, C.pair]
    have := Rat.mul_le_mul_of_nonneg_left hz (Rat.le_of_lt hl)
    grind only

theorem capacitor_passive {c : Rat} (hc : 0 < c) : Passive (capacitor c) :=
  passive_invert (inductor_passive hc)

/-- Finite expressions built from positive resistors, inductors and
capacitors with the three impedance operations. -/
inductive RLC : Z → Prop where
  | R {r : Rat} (hr : 0 < r) : RLC (resistor r)
  | L {l : Rat} (hl : 0 < l) : RLC (inductor l)
  | C {c : Rat} (hc : 0 < c) : RLC (capacitor c)
  | add {A B} (a : RLC A) (b : RLC B) : RLC (series A B)
  | inv {A} (a : RLC A) : RLC (invert A)
  | par {A B} (a : RLC A) (b : RLC B) : RLC (parallel A B)

theorem rlc_passive {A : Z} (h : RLC A) : Passive A := by
  induction h with
  | R h => exact resistor_passive h
  | L h => exact inductor_passive h
  | C h => exact capacitor_passive h
  | add _ _ a b => exact passive_series a b
  | inv _ a => exact passive_invert a
  | par _ _ a b => exact passive_parallel a b

theorem rlc_pr {A : Z} (h : RLC A) (hd : Hurwitz A.den) : PR A :=
  ⟨hd, (rlc_passive h).1⟩

/-! ### Exact biquadratic criterion -/

structure Quad where
  a : Rat
  b : Rat
  c : Rat

def Quad.pos (p : Quad) := 0 < p.a ∧ 0 < p.b ∧ 0 < p.c
def Quad.poly (p : Quad) : Poly :=
  .add (.add (.mul (.const p.a) (.mul .s .s)) (.mul (.const p.b) .s)) (.const p.c)

def biquad (p q : Quad) : Z := ⟨p.poly, q.poly⟩

def cross (p q : Quad) := p.a*q.c + p.c*q.a
def test (p q : Quad) := cross p q ≤ p.b*q.b ∨
  (cross p q - p.b*q.b)^2 ≤ 4*p.a*p.c*q.a*q.c

private theorem eval_quad (p : Quad) (z : C) : p.poly.eval z =
    ⟨p.a*(z.re^2-z.im^2) + p.b*z.re + p.c, (2*p.a*z.re+p.b)*z.im⟩ := by
  simp only [Quad.poly, Poly.eval, C.mul, C.add, C.mk.injEq]
  grind only

/-- A uniform bound valid on the entire closed right half-plane.
For small imaginary part use the real part, otherwise use the imaginary part. -/
theorem quad_hurwitz {p : Quad} (hp : p.pos) : Hurwitz p.poly := by
  obtain ⟨ha, hb, hc⟩ := hp
  let t := p.c / (2*p.a)
  let d := p.c / 2
  have h2 : 0 < 2*p.a := by grind only
  have ht : 0 < t := (Rat.lt_div_iff h2).mpr (by grind only)
  have hd : 0 < d := (Rat.lt_div_iff (by decide : (0:Rat)<2)).mpr (by grind only)
  have he : d*2 = p.c := Rat.div_mul_cancel (by decide)
  have he' : t*(2*p.a) = p.c := Rat.div_mul_cancel (Rat.ne_of_gt h2)
  have hx : 0 < d^2 := Rat.pow_pos hd
  have hy : 0 < p.b^2*t := Rat.mul_pos (Rat.pow_pos hb) ht
  intro _
  refine ⟨min (d^2) (p.b^2*t), by rw [Rat.min_def]; split <;> assumption, ?_⟩
  intro z hz _
  rw [mag, eval_quad]
  simp only [C.sq]
  by_cases h : z.im^2 ≤ t
  · have h₁ := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt h2)
    rw [he', show z.im^2*(2*p.a) = 2*(p.a*z.im^2) by grind only] at h₁
    have h₂ := Rat.mul_nonneg (Rat.le_of_lt ha) (sqnn z.re)
    have h₃ := Rat.mul_nonneg (Rat.le_of_lt hb) hz
    have hr : d ≤ p.a*(z.re^2-z.im^2) + p.b*z.re + p.c := by
      rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]
      grind only
    have := sqle (Rat.le_of_lt hd) hr
    have := sqnn ((2*p.a*z.re+p.b)*z.im)
    rw [Rat.min_def]
    split <;> grind only
  · have h₁ := Rat.mul_nonneg (Rat.le_of_lt h2) hz
    have hr := sqle (Rat.le_of_lt hb) (show p.b ≤ 2*p.a*z.re+p.b by grind only)
    have := multle (sqnn _) hr (Rat.le_of_lt ht) (Rat.not_le.mp h |> Rat.le_of_lt)
    have := sqnn (p.a*(z.re^2-z.im^2) + p.b*z.re + p.c)
    rw [show ∀ a b : Rat, (a*b)^2 = a^2*b^2 by intros; grind only, Rat.min_def]
    split <;> grind only

theorem biquad_axis (p q : Quad) (w : Rat) :
    margin (biquad p q) (jw w) =
      (p.a*q.a)*(w^2)^2 - (cross p q-p.b*q.b)*w^2 + p.c*q.c := by
  simp only [margin, biquad, eval_quad, C.pair, jw, cross]
  grind only

theorem biquad_pr_iff {p q : Quad} (hp : p.pos) (hq : q.pos) :
    PR (biquad p q) ↔ test p q := by
  have hs : Hurwitz (biquad p q).den := quad_hurwitz hq
  rw [PR, and_iff_right hs, Axis]
  simp only [biquad_axis]
  rw [even_quartic_test (Rat.mul_pos hp.1 hq.1) (Rat.mul_pos hp.2.2 hq.2.2),
    show 4*(p.a*q.a)*(p.c*q.c) = 4*p.a*p.c*q.a*q.c by grind only, test]
  grind only

/-- At a double root, strictness on rational frequencies fails precisely
when the vertex is the square of a rational frequency. -/
theorem biquad_strictPR_iff {p q : Quad} (hp : p.pos) (hq : q.pos) :
    StrictPR (biquad p q) ↔ test p q ∧
      ((cross p q - p.b*q.b)^2 = 4*p.a*p.c*q.a*q.c →
        ∀ w : Rat, 2*(p.a*q.a)*w^2 ≠ cross p q - p.b*q.b) := by
  let T := cross p q - p.b*q.b
  let A := p.a*q.a
  let D := 4*p.a*p.c*q.a*q.c
  have ha : 0 < A := Rat.mul_pos hp.1 hq.1
  have he (w : Rat) : 4*A * margin (biquad p q) (jw w) =
      (2*A*w^2-T)^2 + (D-T^2) := by
    rw [biquad_axis]
    unfold D A T; grind only
  constructor
  · intro h
    have weak : PR (biquad p q) := ⟨h.1,fun w => Rat.le_of_lt (h.2 w)⟩
    refine ⟨(biquad_pr_iff hp hq).mp weak,fun hd w hw => ?_⟩
    have hpos := Rat.mul_pos (show 0 < 4*A by grind only) (h.2 w)
    change T^2 = D at hd
    change 2*A*w^2 = T at hw
    rw [he, hw, Rat.sub_self, hd, Rat.sub_self] at hpos
    revert hpos; decide +kernel
  · rintro ⟨h,k⟩
    have weak := (biquad_pr_iff hp hq).mpr h
    refine ⟨weak.1,fun w => Rat.lt_of_le_of_ne (weak.2 w) ?_⟩
    intro hz
    have ht : 0 < T := by
      have heq : T*w^2 = A*(w^2)^2+p.c*q.c := by
        rw [biquad_axis] at hz
        unfold T A; grind only
      have h₁ := Rat.mul_nonneg (Rat.le_of_lt ha) (sqnn (w^2))
      have h₂ := Rat.mul_pos hp.2.2 hq.2.2
      apply Rat.lt_of_mul_lt_mul_right (c := w^2) _ (sqnn _)
      rw [Rat.zero_mul, heq]
      grind only
    have hd : T^2 ≤ D := h.resolve_left (by unfold T at ht; grind only)
    have hc := he w
    rw [← hz, Rat.mul_zero] at hc
    have hn := sqnn (2*A*w^2-T)
    have eq : T^2 = D := by grind only
    have ne : 2*A*w^2 ≠ T := k eq w
    have := Lean.Grind.OrderedRing.sq_pos (a := 2*A*w^2-T) (by grind only)
    grind only

private theorem interior_bound {p q : Quad} (hp : p.pos) (hq : q.pos)
    (z : C) (hx : 0 ≤ z.re) :
    (p.b*q.c + p.c*q.b)*z.re + margin (biquad p q) (jw z.im) ≤ margin (biquad p q) z := by
  let a := p.a*q.a
  let b := p.a*q.b+p.b*q.a
  let c := p.a*q.c+p.b*q.b+p.c*q.a
  have hid : margin (biquad p q) z =
      (p.b*q.c + p.c*q.b)*z.re + margin (biquad p q) (jw z.im) +
      a*z.re^2*z.re^2 + b*z.re^2*z.re + c*z.re^2 + ((2*a*z.re+b)*z.re)*z.im^2 := by
    simp only [a, b, c, margin, biquad, eval_quad, jw, C.pair]
    grind only
  obtain ⟨ha, hb, hc⟩ := hp
  obtain ⟨hd, he, hf⟩ := hq
  have h₁ : 0 < a := Rat.mul_pos ha hd
  have h₂ : 0 < b := pos_sum (Rat.mul_pos ha he) (Rat.mul_pos hb hd)
  have h₃ : 0 < c := pos_sum (pos_sum (Rat.mul_pos ha hf) (Rat.mul_pos hb he)) (Rat.mul_pos hc hd)
  have h₄ : 0 ≤ 2*a*z.re+b := by
    have := Rat.mul_nonneg (show 0 ≤ 2*a by grind only) hx
    grind only
  have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt h₁) (sqnn z.re)) (sqnn z.re)
  have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt h₂) (sqnn z.re)) hx
  have := Rat.mul_nonneg (Rat.le_of_lt h₃) (sqnn z.re)
  have := Rat.mul_nonneg (Rat.mul_nonneg h₄ hx) (sqnn z.im)
  rw [hid]
  grind only

private theorem lower_shift {f : C → Rat} (hf : Lower 0 f) {x : Rat}
    (hx : 0 < x) : Lower x f := by
  intro M
  obtain ⟨d, hd, h⟩ := hf M
  exact ⟨d, hd, fun z hz => h z (Rat.le_trans (Rat.le_of_lt hx) hz)⟩

/-- The same finite test also ensures positivity inside the half-plane. -/
theorem biquad_passive_iff {p q : Quad} (hp : p.pos) (hq : q.pos) :
    Passive (biquad p q) ↔ test p q := by
  rw [← biquad_pr_iff hp hq]
  constructor
  · exact fun h => ⟨quad_hurwitz hq, h.1⟩
  · intro h
    refine ⟨h.2, fun x hx =>
      ⟨lower_shift (quad_hurwitz hp) hx, lower_shift (quad_hurwitz hq) hx, ?_⟩⟩
    have hd := pos_sum (Rat.mul_pos hp.2.1 hq.2.2) (Rat.mul_pos hp.2.2 hq.2.1)
    apply lower_mono (lower_const x (Rat.mul_pos hd hx))
    intro z hz
    have := Rat.mul_le_mul_of_nonneg_left hz (Rat.le_of_lt hd)
    have := interior_bound hp hq z (Rat.le_trans (Rat.le_of_lt hx) hz)
    have := h.2 z.im
    grind only

/-- Uniform positivity on each bounded part of the closed right half-plane
excludes a double boundary root, including at irrational frequencies. -/
theorem biquad_strongPR_iff {p q : Quad} (hp : p.pos) (hq : q.pos) :
    StrongPR (biquad p q) ↔ cross p q ≤ p.b*q.b ∨
      (cross p q-p.b*q.b)^2 < 4*p.a*p.c*q.a*q.c := by
  let T := cross p q-p.b*q.b
  let A := p.a*q.a
  let B := p.c*q.c
  let D := 4*p.a*p.c*q.a*q.c
  have ha : 0 < A := Rat.mul_pos hp.1 hq.1
  have hb : 0 < B := Rat.mul_pos hp.2.2 hq.2.2
  have h2 : 0 < 2*A := by grind only
  have h4 : 0 < 4*A := by grind only
  have identity (w : Rat) : 4*A * margin (biquad p q) (jw w) =
      (T-2*A*w^2)^2 + (D-T^2) := by
    rw [biquad_axis]
    unfold D A T; grind only
  rw [StrongPR, positiveOn_iff]
  constructor
  · intro h
    by_cases hle : cross p q ≤ p.b*q.b
    · exact .inl hle
    right
    have ht : 0 < T := by unfold T; grind only
    let t := T/(2*A)
    have hpos : 0 < t := (Rat.lt_div_iff h2).mpr (by grind only)
    obtain ⟨δ,hδ,k⟩ := h t
    obtain ⟨d,hd,hd'⟩ := unit_gap (Rat.mul_pos h4 hδ)
    obtain ⟨w,hw,hw'⟩ := square_approx hpos
      (show 0 < d/(2*A) from (Rat.lt_div_iff h2).mpr (by grind only))
    have hw2 : (jw w).sq ≤ t := by
      simp only [jw, C.sq]
      rw [show (0:Rat)^2 = 0 by decide]
      grind only
    have hmin := Rat.mul_le_mul_of_nonneg_left (k (jw w) Rat.le_refl hw2) (Rat.le_of_lt h4)
    rw [identity] at hmin
    have eq : (t-w^2)*(2*A) = T-2*A*w^2 := by
      have : t*(2*A) = T := Rat.div_mul_cancel (Rat.ne_of_gt h2)
      grind only
    have h₁ := Rat.mul_nonneg hw (Rat.le_of_lt h2)
    have h₂ := (Rat.lt_div_iff h2).mp hw'
    rw [eq] at h₁ h₂
    have := sqle h₁ (Rat.le_of_lt h₂)
    change T^2 < D
    grind only
  · intro h
    have axisBound : ∃ δ, 0 < δ ∧ ∀ w, δ ≤ margin (biquad p q) (jw w) := by
      rcases h with h | h
      · refine ⟨B,hb,fun w => ?_⟩
        have := Rat.mul_nonneg (Rat.le_of_lt ha) (sqnn (w^2))
        have h₁ := Rat.mul_le_mul_of_nonneg_right (show T ≤ 0 by unfold T; grind only) (sqnn w)
        rw [Rat.zero_mul] at h₁
        rw [biquad_axis]
        change B ≤ A*(w^2)^2-T*w^2+B
        grind only
      · change T^2 < D at h
        refine ⟨(D-T^2)/(4*A),(Rat.lt_div_iff h4).mpr (by grind only),fun w => ?_⟩
        apply Rat.le_of_mul_le_mul_right _ h4
        rw [Rat.div_mul_cancel (Rat.ne_of_gt h4),Rat.mul_comm _ (4*A),identity]
        have := sqnn (T-2*A*w^2)
        grind only
    obtain ⟨δ,hδ,k⟩ := axisBound
    intro _
    refine ⟨δ,hδ,fun z hz _ => ?_⟩
    have hd := pos_sum (Rat.mul_pos hp.2.1 hq.2.2) (Rat.mul_pos hp.2.2 hq.2.1)
    have := Rat.mul_nonneg (Rat.le_of_lt hd) hz
    have := interior_bound hp hq z hz
    have := k z.im
    grind only

#print axioms square_approx
#print axioms even_quartic_test
#print axioms hermitian_sum
#print axioms realPart_nonneg
#print axioms pr_iff_realPart
#print axioms strictPR_iff_realPart
#print axioms axis_series
#print axioms axis_invert
#print axioms axis_parallel
#print axioms pr_series
#print axioms pr_invert_iff
#print axioms pr_parallel_iff
#print axioms strictPR_series
#print axioms strictPR_invert_iff
#print axioms strictPR_parallel_iff
#print axioms axis_inversion_obstruction
#print axioms axis_parallel_obstruction
#print axioms positiveOn_iff
#print axioms series_norm_bound
#print axioms strongPR_series
#print axioms strongPR_invert
#print axioms strongPR_parallel
#print axioms strongPR_strict
#print axioms passive_series
#print axioms passive_invert
#print axioms passive_parallel
#print axioms resistor_strong
#print axioms resistor_passive
#print axioms inductor_passive
#print axioms capacitor_passive
#print axioms rlc_passive
#print axioms rlc_pr
#print axioms quad_hurwitz
#print axioms biquad_axis
#print axioms biquad_pr_iff
#print axioms biquad_strictPR_iff
#print axioms biquad_passive_iff
#print axioms biquad_strongPR_iff

end Impedance
