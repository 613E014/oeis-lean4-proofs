import Std

/-!
# Small gain, passivity and the sector condition

All energies and gains are specified on finite horizons over the rationals.
Theorems about feedback bound every solution of the feedback equations.
No existence, linearity or causality assumption is hidden in those equations.
-/

namespace SmallGainPassivityControl

set_option maxHeartbeats 1200000

abbrev Signal (n : Nat) := Fin n → Rat
abbrev System (n : Nat) := Signal n → Signal n

variable {n : Nat}

def add (x y : Signal n) : Signal n := fun i => x i + y i
def sub (x y : Signal n) : Signal n := fun i => x i - y i
def scale (a : Rat) (x : Signal n) : Signal n := fun i => a * x i
def zero (n : Nat) : Signal n := fun _ => 0

def total : {n : Nat} → Signal n → Rat
  | 0, _ => 0
  | n+1, f => f 0 + total (n := n) (fun i => f i.succ)

def dot (x y : Signal n) : Rat := total (fun i => x i * y i)
def energy (x : Signal n) : Rat := dot x x

private theorem sq (x : Rat) : 0 ≤ x * x :=
  by have := Lean.Grind.OrderedRing.sq_nonneg (a := x); grind only

private theorem sq_strict {x : Rat} (h : x ≠ 0) : 0 < x * x :=
  by have := Lean.Grind.OrderedRing.sq_pos (a := x) h; grind only

private theorem total_le {f g : Signal n} (h : ∀ i, f i ≤ g i) : total f ≤ total g := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have a := h 0
    have b := ih (f := fun i => f i.succ) (g := fun i => g i.succ) (fun i => h i.succ)
    simp only [total]
    grind only

private theorem total_scale (c : Rat) (f : Signal n) :
    total (fun i => c * f i) = c * total f := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simpa only [scale, total, Rat.mul_add] using
      congrArg (c * f 0 + ·) (ih (fun i => f i.succ))

private theorem dot_symm (x y : Signal n) : dot x y = dot y x :=
  congrArg total (funext fun i => Rat.mul_comm (x i) (y i))

private theorem dot_add (x y z : Signal n) : dot (add x y) z = dot x z + dot y z := by
  induction n with
  | zero => simp only [dot, total]; grind only
  | succ n ih =>
    have h := ih (fun i => x i.succ) (fun i => y i.succ) (fun i => z i.succ)
    simp only [dot, add, total] at *
    grind only

private theorem dot_sub (x y z : Signal n) : dot (sub x y) z = dot x z - dot y z := by
  induction n with
  | zero => simp only [dot, total]; grind only
  | succ n ih =>
    have h := ih (fun i => x i.succ) (fun i => y i.succ) (fun i => z i.succ)
    simp only [dot, sub, total] at *
    grind only

private theorem dot_scale (c : Rat) (x y : Signal n) :
    dot (scale c x) y = c * dot x y := by
  simpa only [dot, scale, Rat.mul_assoc] using total_scale c (fun i => x i * y i)

private theorem dot_zero (x : Signal n) : dot (zero n) x = 0 := by
  have h : zero n = scale 0 x := by funext i; simp [zero, scale]
  rw [h, dot_scale, Rat.zero_mul]

private theorem energy_zero : energy (zero n) = 0 := dot_zero _

private theorem energy_scale (c : Rat) (x : Signal n) :
    energy (scale c x) = c * c * energy x := by
  unfold energy
  rw [dot_scale, dot_symm x (scale _ _), dot_scale, Rat.mul_assoc]

private theorem energy_add (x y : Signal n) :
    energy (add x y) = energy x + energy y + 2 * dot x y := by
  unfold energy
  rw [dot_add, dot_symm x, dot_symm y, dot_add, dot_add, dot_symm y x]
  grind only

private theorem energy_sub (x y : Signal n) :
    energy (sub x y) = energy x + energy y - 2 * dot x y := by
  unfold energy
  rw [dot_sub, dot_symm x, dot_symm y, dot_sub, dot_sub, dot_symm y x]
  grind only

theorem energy_nonneg (x : Signal n) : 0 ≤ energy x := by
  rw [← energy_zero (n := n)]
  exact total_le fun i => by simpa [zero] using sq (x i)

theorem energy_eq_zero (x : Signal n) : energy x = 0 ↔ x = zero n := by
  refine ⟨?_, fun h => h ▸ energy_zero⟩
  induction n with
  | zero => exact fun _ => funext fun i => Fin.elim0 i
  | succ n ih =>
    intro h
    let y : Signal n := fun i => x i.succ
    change x 0 * x 0 + energy y = 0 at h
    have hy := energy_nonneg y
    have hx : x 0 = 0 := by
      apply Classical.byContradiction
      intro hh
      have := sq_strict hh
      grind only
    have hz := ih y (by grind only)
    funext i
    rcases Fin.eq_zero_or_eq_succ i with hi | ⟨j, hi⟩
    · rw [hi]
      exact hx
    · rw [hi]
      exact congrFun hz j

theorem cauchy_schwarz (x y : Signal n) :
    dot x y * dot x y ≤ energy x * energy y := by
  by_cases h : energy y = 0
  · rw [h, (energy_eq_zero y).mp h, dot_symm, dot_zero]
    grind only
  have p : 0 < energy y := by have := energy_nonneg y; grind only
  have d := energy_nonneg (sub (scale (energy y) x) (scale (dot x y) y))
  rw [energy_sub, energy_scale, energy_scale, dot_scale, dot_symm x (scale _ _), dot_scale,
    dot_symm y x] at d
  apply Rat.le_of_mul_le_mul_left _ p
  grind only

/-- Squaring the cross term retains both the ordinary and reverse triangles. -/
theorem triangle_squared (x y : Signal n) :
    (energy (add x y) - energy x - energy y) ^ 2 ≤ 4 * energy x * energy y ∧
    (energy (sub x y) - energy x - energy y) ^ 2 ≤ 4 * energy x * energy y := by
  have := cauchy_schwarz x y
  rw [energy_add, energy_sub]
  constructor <;> grind only

theorem weighted_young (x y ε : Rat) (h : 0 < ε) :
    (x + y) ^ 2 ≤ (1 + ε) * x ^ 2 + (1 + ε⁻¹) * y ^ 2 := by
  have hi := Rat.inv_mul_cancel ε (Rat.ne_of_gt h)
  have d := sq (ε * x - y)
  have := congrArg (· * y ^ 2) hi
  apply Rat.le_of_mul_le_mul_left _ h
  grind only

theorem signal_young (x y : Signal n) {ε : Rat} (h : 0 < ε) :
    energy (add x y) ≤ (1 + ε) * energy x + (1 + ε⁻¹) * energy y := by
  have hi := Rat.inv_mul_cancel ε (Rat.ne_of_gt h)
  have d := energy_nonneg (sub (scale ε x) y)
  have := congrArg (· * energy y) hi
  rw [energy_sub, energy_scale, dot_scale] at d
  rw [energy_add]
  apply Rat.le_of_mul_le_mul_left _ h
  grind only


/-- When a,b ≥ 0 this represents x ≤ (√a + √b)², including x ≤ a + b. -/
def Bound (x a b : Rat) : Prop :=
  x ≤ a + b ∨ (x - a - b) ^ 2 ≤ 4 * a * b

/-- A rational family of supporting lines to the square-root bound. -/
def Weighted (x a b : Rat) : Prop :=
  ∀ u v : Rat, 0 < u → 0 < v → u*v*x ≤ (u+v)*(v*a+u*b)

private theorem sq_compare {x y : Rat} (hy : 0 ≤ y) (h : x*x ≤ y*y) : x ≤ y := by
  apply Classical.byContradiction
  intro hn
  have p : 0 < (x-y)*(x+y) := Rat.mul_pos (by grind only) (by grind only)
  grind only

private theorem weight_of_bound {x a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Bound x a b) : Weighted x a b := by
  intro u v hu hv
  have pa := Rat.mul_nonneg (sq v) ha
  have pb := Rat.mul_nonneg (sq u) hb
  have pu := Rat.mul_pos hu hv
  rcases h with h|h
  · have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt pu)
    grind only
  · have d := Rat.mul_le_mul_of_nonneg_left h (sq (u*v))
    have t := sq (v*v*a-u*u*b)
    have w : u*v*(x-a-b) ≤ v*v*a+u*u*b :=
      sq_compare (by grind only) (by grind only)
    grind only

private theorem bound_of_weight {x a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Weighted x a b) : Bound x a b := by
  by_cases h0 : x ≤ a + b
  · exact Or.inl h0
  right
  have hp : 0 < x-a-b := by grind only
  by_cases h1 : 0 < a
  · have := h (2*a) (x-a-b) (by grind only) hp
    apply Rat.le_of_mul_le_mul_left _ h1
    grind only
  by_cases h2 : 0 < b
  · have := h (x-a-b) (2*b) hp (by grind only)
    apply Rat.le_of_mul_le_mul_left _ h2
    grind only
  have := h 1 1 (by decide) (by decide)
  grind only

theorem bound_iff_weighted {x a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Bound x a b ↔ Weighted x a b :=
  ⟨weight_of_bound ha hb, bound_of_weight ha hb⟩

private theorem weight_mono {x a b d : Rat} (h : Weighted x a b) (hbd : b ≤ d) :
    Weighted x a d := by
  intro u v hu hv
  have h0 := h u v hu hv
  have h1 := Rat.mul_le_mul_of_nonneg_left hbd
    (Rat.le_of_lt (Rat.mul_pos (show 0 < u+v by grind only) hu))
  grind only

private theorem weight_scale {x a b c : Rat} (hc : 0 ≤ c) (h : Weighted x a b) :
    Weighted (c*x) (c*a) (c*b) := by
  intro u v hu hv
  have := Rat.mul_le_mul_of_nonneg_left (h u v hu hv) hc
  grind only

private theorem bound_zero {x a : Rat} (h : Bound x a 0) : x ≤ a := by
  rcases h with h | h
  · grind only
  · have d : x-a ≤ 0 := sq_compare Rat.le_refl (by grind only)
    grind only

private theorem weighted_zero {x a : Rat} (ha : 0 ≤ a) (h : Weighted x a 0) : x ≤ a :=
  bound_zero (bound_of_weight ha Rat.le_refl h)


/-- Combine two weighted triangle estimates. The three positive weights allocate
the external components and the recirculated component in the proportions
u(1-p), v(1-p), (u+v)p. -/
private theorem eliminate {x y A B p : Rat} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : 0 ≤ p) (hs : p < 1)
    (h1 : Weighted x A y) (h2 : Weighted y B (p*p*x)) :
    Bound ((1-p)^2*x) A B := by
  by_cases hz : p = 0
  · subst p
    have hy := weighted_zero hB (by simpa using h2 : Weighted y B 0)
    have he : (1-(0 : Rat))^2*x = x := by grind only
    rw [he]
    exact bound_of_weight hA hB (weight_mono h1 hy)
  have pp : 0 < p := by grind only
  apply bound_of_weight hA hB
  intro u v hu hv
  let S := u+v
  let a := u*(1-p)
  let b := v*(1-p)
  let c := S*p
  have pf : 0 < 1-p := by grind only
  have pS : 0 < S := by unfold S; grind only
  have pa : 0 < a := Rat.mul_pos hu pf
  have pb : 0 < b := Rat.mul_pos hv pf
  have pc : 0 < c := Rat.mul_pos pS pp
  have pbc : 0 < b+c := by grind only
  have r1 := Rat.mul_le_mul_of_nonneg_left (h1 a (b+c) pa pbc)
    (Rat.le_of_lt (Rat.mul_pos pb pc))
  have r2 := Rat.mul_le_mul_of_nonneg_left (h2 b c pb pc)
    (Rat.le_of_lt (Rat.mul_pos pS pa))
  apply Rat.le_of_mul_le_mul_left _
    (Rat.mul_pos (Rat.mul_pos pbc pc) pf)
  dsimp [a,b,c,S] at r1 r2 ⊢
  grind only

def Gain (G : System n) (g : Rat) : Prop :=
  0 ≤ g ∧ ∀ x, energy (G x) ≤ g*g*energy x

structure Feedback (G H : System n) (r s x y : Signal n) : Prop where
  first : x = sub r (H y)
  second : y = add s (G x)

private theorem weighted_inputs {G H : System n} {g h : Rat} {r s x y : Signal n}
    (hg : Gain G g) (hh : Gain H h) (fb : Feedback G H r s x y) :
    Weighted (energy x) (energy r) (h*h*energy y) ∧
    Weighted (energy y) (energy s) (g*g*energy x) := by
  constructor
  · rw [fb.first]
    exact weight_mono (weight_of_bound (energy_nonneg r) (energy_nonneg (H y))
      (Or.inr (triangle_squared r (H y)).2)) (hh.2 y)
  · rw [fb.second]
    exact weight_mono (weight_of_bound (energy_nonneg s) (energy_nonneg (G x))
      (Or.inr (triangle_squared s (G x)).1)) (hg.2 x)

/-- Sharp componentwise estimates for arbitrary inputs and arbitrary systems,
including either gain equal to zero. -/
theorem small_gain {G H : System n} {g h : Rat} {r s x y : Signal n}
    (hg : Gain G g) (hh : Gain H h) (hp : g*h < 1) (fb : Feedback G H r s x y) :
    Bound ((1-g*h)^2*energy x) (energy r) (h*h*energy s) ∧
    Bound ((1-g*h)^2*energy y) (energy s) (g*g*energy r) := by
  obtain ⟨hx,hy⟩ := weighted_inputs hg hh fb
  have h0 := Rat.mul_nonneg hg.1 hh.1
  constructor
  · apply eliminate (energy_nonneg r) (Rat.mul_nonneg (sq h) (energy_nonneg s)) h0 hp hx
    rw [show g*h*(g*h)*energy x = h*h*(g*g*energy x) by grind only]
    exact weight_scale (sq h) hy
  · apply eliminate (energy_nonneg s) (Rat.mul_nonneg (sq g) (energy_nonneg r)) h0 hp hy
    rw [show g*h*(g*h)*energy y = g*g*(h*h*energy y) by grind only]
    exact weight_scale (sq g) hx


private theorem scaled_cross {x A B h : Rat} (pA : 0 ≤ A) (pB : 0 ≤ B) (ph : 0 ≤ h)
    (hx : Bound x A (h*h*B)) {u v : Rat} (hu : 0 < u) (hv : 0 < v) :
    u*v*(x-A-h*h*B) ≤ h*(v*v*A+u*u*B) := by
  by_cases h0 : h = 0
  · subst h
    have q := bound_zero (by simpa using hx : Bound x A 0)
    have := Rat.mul_le_mul_of_nonneg_left q (Rat.le_of_lt (Rat.mul_pos hu hv))
    grind only
  have hp : 0 < h := by grind only
  have := weight_of_bound pA (Rat.mul_nonneg (sq h) pB) hx u (v*h) hu (Rat.mul_pos hv hp)
  apply Rat.le_of_mul_le_mul_left _ hp
  grind only

/-- The two diagonal entries and the determinant of the comparison matrix
must be nonnegative. This avoids adjoining the spectral norm to ℚ. -/
def GainTest (g h K : Rat) : Prop :=
  let D := (1-g*h)^2
  let a := K*D - 1 - g*g
  let b := K*D - 1 - h*h
  0 ≤ a ∧ 0 ≤ b ∧ (g+h)^2 ≤ a*b

private theorem absorb_cross {A B a b c z : Rat}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : c^2 ≤ a*b)
    (hx : ∀ u v : Rat, 0 < u → 0 < v → u*v*z ≤ c*(v*v*A+u*u*B)) :
    z ≤ a*A+b*B := by
  by_cases hz : c = 0
  · subst c
    have h := hx 1 1 (by decide) (by decide)
    have l := Rat.mul_nonneg ha hA
    have r := Rat.mul_nonneg hb hB
    grind only
  have pc : 0 < c := by grind only
  have pa : 0 < a := by
    by_cases h0 : a = 0
    · subst a
      have := sq_strict hz
      grind only
    grind only
  have h := hx c a pc pa
  have t := Rat.mul_le_mul_of_nonneg_left hd (Rat.mul_nonneg hc hB)
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos pc pa)
  grind only

theorem stacked_small_gain {G H : System n} {g h K : Rat} {r s x y : Signal n}
    (hg : Gain G g) (hh : Gain H h) (hp : g*h < 1) (fb : Feedback G H r s x y)
    (test : GainTest g h K) :
    energy x + energy y ≤ K*(energy r + energy s) := by
  obtain ⟨hx,hy⟩ := small_gain hg hh hp fb
  have pr := energy_nonneg r
  have ps := energy_nonneg s
  have h0 := hg.1
  have h1 := hh.1
  have h2 : 0 ≤ g+h := by grind only
  let D := (1-g*h)^2
  have h3 : 0 < D := Lean.Grind.OrderedRing.sq_pos (a := 1-g*h) (by grind only)
  have he : D*energy x - energy r - h*h*energy s +
      (D*energy y - energy s - g*g*energy r) ≤
      (K*D-1-g*g)*energy r + (K*D-1-h*h)*energy s := by
    apply absorb_cross pr ps test.1 test.2.1 h2 test.2.2
    intro u v hu hv
    have e1 := scaled_cross pr ps h1 hx hu hv
    have e2 := scaled_cross ps pr h0 hy hv hu
    unfold D
    grind only
  apply Rat.le_of_mul_le_mul_left _ h3
  grind only

/-- Universal squared gain at all horizons, with both disturbances present. -/
def UniversalGain (g h K : Rat) : Prop :=
  ∀ {m : Nat} {G H : System m} {r s x y : Signal m},
    Gain G g → Gain H h → Feedback G H r s x y →
    energy x + energy y ≤ K*(energy r + energy s)

theorem gain_scale {g : Rat} (h : 0 ≤ g) :
    Gain (n := n) (scale g) g ∧ Gain (n := n) (scale (-g)) g := by
  constructor
  · exact ⟨h, fun x => by rw [energy_scale]; exact Rat.le_refl⟩
  · refine ⟨h, fun x => ?_⟩
    rw [energy_scale]
    grind only

/-- Static gains with opposite signs attain both triangular bounds on
collinear inputs with nonnegative coefficients. -/
theorem extremal_feedback (g h t s : Rat) (z : Signal n) :
    Feedback (scale g) (scale (-h)) (scale ((1-g*h)*t) z) (scale ((1-g*h)*s) z)
      (scale (t+h*s) z) (scale (s+g*t) z) := by
  constructor <;> funext i <;> simp only [sub, add, scale] <;> grind only

private theorem necessary_psd {a b c : Rat}
    (h : ∀ t s : Rat, 2*c*t*s ≤ a*t*t+b*s*s) : 0 ≤ a ∧ 0 ≤ b ∧ c^2 ≤ a*b := by
  have h1 := h 1 0
  have h2 := h 0 1
  refine ⟨by grind only, by grind only, ?_⟩
  by_cases hz : a = 0
  · subst a
    have hx := h (b+1) c
    have hb : 0 ≤ b := by grind only
    have hw := Rat.mul_nonneg hb (sq c)
    grind only
  have ha : 0 < a := by grind only
  have := h c a
  apply Rat.le_of_mul_le_mul_left _ ha
  grind only

/-- Exact worst-case stacked gain. A larger horizon or nonlinear system
cannot worsen the threshold already required by a single sample. -/
theorem universal_gain_iff {g h K : Rat} (hg : 0 ≤ g) (hh : 0 ≤ h) (hp : g*h < 1) :
    UniversalGain g h K ↔ GainTest g h K := by
  constructor
  · intro hK
    apply necessary_psd
    intro t s
    let z : Signal 1 := fun _ => 1
    have hz : energy z = 1 := by simp [energy,dot,total,z,Rat.add_zero]
    have d := hK (gain_scale hg).1 (gain_scale hh).2 (extremal_feedback g h t s z)
    simp only [energy_scale, hz] at d
    grind only
  · intro test _ _ _ _ _ _ _ hG hH fb
    exact stacked_small_gain hG hH hp fb test


/-! ## Passivity under negative feedback -/

def Passive (G : System n) : Prop := ∀ x, 0 ≤ dot x (G x)

def OutputStrict (G : System n) (δ : Rat) : Prop :=
  0 < δ ∧ ∀ x, δ * energy (G x) ≤ dot x (G x)

theorem strict_passive {G : System n} {δ : Rat} (h : OutputStrict G δ) :
    Passive G := by
  intro x
  exact Rat.le_trans (Rat.mul_nonneg (Rat.le_of_lt h.1) (energy_nonneg _)) (h.2 x)

theorem dissipation_gain {r z : Signal n} {δ : Rat} (hp : 0 < δ)
    (h : δ * energy z ≤ dot r z) : δ^2 * energy z ≤ energy r := by
  by_cases h0 : energy z = 0
  · rw [h0, Rat.mul_zero]
    exact energy_nonneg _
  have hn := energy_nonneg z
  have p : 0 < energy z := by grind only
  have h1 := Rat.mul_nonneg (Rat.le_of_lt hp) hn
  have h2 := Rat.mul_le_mul_of_nonneg_left h h1
  have h3 := Rat.mul_le_mul_of_nonneg_left h (Rat.le_trans h1 h)
  have h4 := cauchy_schwarz r z
  apply Rat.le_of_mul_le_mul_left _ p
  grind only

theorem power_identity {G H : System n} {r s x y : Signal n} (fb : Feedback G H r s x y) :
    dot x (G x) + dot y (H y) = dot r (G x) + dot s (H y) := by
  have h1 := congrArg (fun z => dot z (G x)) fb.first
  have h2 := congrArg (fun z => dot z (H y)) fb.second
  simp only [dot_add, dot_sub] at h1 h2
  rw [dot_symm (H y) (G x)] at h1
  grind only

/-- Both ports may be driven in the supply-rate inequality. -/
theorem passivity_feedback {G H : System n} {r s x y : Signal n} {δ : Rat}
    (hg : Passive G) (hh : OutputStrict H δ) (fb : Feedback G H r s x y) :
    δ*energy (H y) ≤ dot r (G x) + dot s (H y) := by
  rw [← power_identity fb]
  have l := hg x
  have t := hh.2 y
  grind only

/-- Sharp gain 1/δ from the excitation at the strict system's input to its
output, and to the sign-reversed feedback signal. -/
theorem passivity_gain {G H : System n} {s x y : Signal n} {δ : Rat}
    (hg : Passive G) (hh : OutputStrict H δ) (fb : Feedback G H (zero n) s x y) :
    δ^2 * energy (H y) ≤ energy s ∧ δ^2 * energy x ≤ energy s := by
  have d := passivity_feedback hg hh fb
  rw [dot_zero, Rat.zero_add] at d
  have h := dissipation_gain hh.1 d
  refine ⟨h, ?_⟩
  rw [fb.first, energy_sub, energy_zero, dot_zero]
  grind only

theorem two_strict_gain {G H : System n} {r s x y : Signal n} {δ : Rat}
    (hg : OutputStrict G δ) (hh : OutputStrict H δ) (fb : Feedback G H r s x y) :
    δ^2 * (energy (G x) + energy (H y)) ≤ energy r + energy s := by
  have d : δ*(energy (G x) + energy (H y)) ≤ dot r (G x) + dot s (H y) := by
    rw [← power_identity fb]
    have h1 := hg.2 x
    have h2 := hh.2 y
    grind only
  have t := Rat.mul_le_mul_of_nonneg_left d (Rat.le_of_lt hg.1)
  have h1 := energy_nonneg (sub r (scale δ (G x)))
  have h2 := energy_nonneg (sub s (scale δ (H y)))
  rw [energy_sub, energy_scale, dot_symm, dot_scale, dot_symm] at h1 h2
  grind only

/-- Equality at any positive strictness level and any chosen output. -/
theorem passivity_sharp {δ : Rat} (hp : 0 < δ) (z : Signal n) :
    ∃ G H : System n, Passive G ∧ OutputStrict H δ ∧
      Feedback G H (zero n) (scale δ z) (scale (-1) z) (scale δ z) ∧
      H (scale δ z) = z ∧ δ^2 * energy z = energy (scale δ z) := by
  have hi := Rat.inv_mul_cancel δ (Rat.ne_of_gt hp)
  have hz : scale δ⁻¹ (scale δ z) = z := by
    funext i
    simp only [scale, ← Rat.mul_assoc, hi, Rat.one_mul]
  refine ⟨fun _ => zero n, scale δ⁻¹, ?_, ⟨hp, ?_⟩, ?_, hz, ?_⟩
  · intro x
    rw [dot_symm, dot_zero]
    exact Rat.le_refl
  · intro x
    rw [energy_scale, dot_symm, dot_scale]
    change δ * (δ⁻¹ * δ⁻¹ * energy x) ≤ δ⁻¹ * energy x
    rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_comm δ, hi, Rat.one_mul]
    exact Rat.le_refl
  · constructor
    · rw [hz]
      funext i
      simp only [sub,scale,zero]
      grind only
    · funext i
      simp only [add,zero,Rat.add_zero]
  · rw [energy_scale]
    grind only


/-! The two-input claim with just one strict system fails even for a fixed,
uniquely solvable loop. The first operator is a state-dependent multiple of
a quarter turn. Its power is identically zero. -/

def pair (a b : Rat) : Signal 2 := fun i => if i = 0 then a else b

private theorem pair_fst (a b : Rat) : pair a b 0 = a := by simp [pair]
private theorem pair_snd (a b : Rat) : pair a b 1 = b := by simp [pair]

private theorem dot_pair (u v : Signal 2) :
    dot u v = u 0 * v 0 + u 1 * v 1 := by
  simp only [dot,total,Rat.add_zero]
  rfl

private theorem two_ext {u v : Signal 2} (h : u 0 = v 0) (k : u 1 = v 1) : u = v := by
  funext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> assumption

def lossless (u : Signal 2) : Signal 2 := pair (-(u 0)*u 1) (u 0*u 0)

def project (u : Signal 2) : Signal 2 := pair 0 (u 1)

theorem example_passivity : Passive lossless ∧ OutputStrict project 1 := by
  refine ⟨fun u => ?_, by decide, fun u => ?_⟩ <;>
    simp only [energy,dot_pair,lossless,project,pair_fst,pair_snd] <;> grind only

def exampleFirst (r s : Signal 2) : Signal 2 := pair (r 0) (r 1 - s 1 - r 0*r 0)

theorem example_well_posed (r s x y : Signal 2) :
    Feedback lossless project r s x y ↔
      x = exampleFirst r s ∧ y = add s (lossless (exampleFirst r s)) := by
  constructor
  · intro h
    have p := congrFun h.first 0
    have q := congrFun h.first 1
    have t := congrFun h.second 1
    simp only [sub,add,project,lossless,pair_fst,pair_snd] at p q t
    have hx : x = exampleFirst r s := by
      apply two_ext <;> simp only [exampleFirst,pair_fst,pair_snd] <;> grind only
    exact ⟨hx, by rw [h.second, hx]⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨?_,rfl⟩
    apply two_ext <;>
      simp only [exampleFirst,sub,add,project,lossless,pair_fst,pair_snd] <;> grind only

/-- No finite squared gain from the two disturbances to even the output
of the strict system. The other disturbance can be identically zero. -/
theorem passivity_unbounded {C : Rat} (hc : 0 ≤ C) :
    ∃ r x y : Signal 2, Feedback lossless project r (zero 2) x y ∧
      C*(energy r + energy (zero 2)) < energy (project y) := by
  let t := C+1
  let r := pair t 0
  let x := exampleFirst r (zero 2)
  refine ⟨r,x,add (zero 2) (lossless x), (example_well_posed ..).mpr ⟨rfl,rfl⟩, ?_⟩
  have ht : 0 < t := by unfold t; grind only
  have hq : C < t*t := by unfold t; have := sq C; grind only
  have h := Rat.mul_lt_mul_of_pos_left hq (Rat.mul_pos ht ht)
  rw [energy_zero]
  simp only [energy,dot_pair,project,add,lossless,x,exampleFirst,r,pair_fst,pair_snd,zero]
  grind only


/-! ## Memoryless sectors and loop transformations -/

def lift (φ : Rat → Rat) : System n := fun x i => φ (x i)

def Sector (α β : Rat) (φ : Rat → Rat) : Prop :=
  ∀ t, 0 ≤ (φ t - α*t)*(β*t - φ t)

def shift (α : Rat) (φ : Rat → Rat) (t : Rat) := φ t - α*t
def radius (α β : Rat) : Rat := (β-α)/2
def center (α β : Rat) : Rat := α + radius α β
def normalize (α β : Rat) (φ : Rat → Rat) (t : Rat) :=
  (radius α β)⁻¹ * (φ t - center α β*t)

variable {α β : Rat} {φ : Rat → Rat}

private theorem diameter (α β : Rat) : 2 * radius α β = β-α := by
  rw [radius, Rat.mul_comm]
  exact Rat.div_mul_cancel (by decide)

private theorem radius_pos (h : α < β) : 0 < radius α β := by
  have := diameter α β
  grind only

private theorem scalar_strict (h : α < β) (t : Rat) :
    0 ≤ (φ t - α*t)*(β*t - φ t) ↔
    (β-α)⁻¹ * (shift α φ t * shift α φ t) ≤ t * shift α φ t := by
  have hd : 0 < β-α := by grind only
  have h1 := Rat.inv_mul_cancel (β-α) (Rat.ne_of_gt hd)
  have he := congrArg (· * (shift α φ t * shift α φ t)) h1
  unfold shift at he ⊢
  constructor
  · intro hs
    apply Rat.le_of_mul_le_mul_left _ hd
    grind only
  · intro hi
    have hm := Rat.mul_le_mul_of_nonneg_left hi (Rat.le_of_lt hd)
    grind only

theorem sector_iff_passivity (h : α < β) :
    Sector α β φ ↔ ∀ n, OutputStrict (n := n) (lift (shift α φ)) (β-α)⁻¹ := by
  constructor
  · intro hs n
    have hd : 0 < β-α := by grind only
    refine ⟨Rat.inv_pos.mpr hd, fun x => ?_⟩
    unfold energy dot
    rw [← total_scale]
    exact total_le fun i => (scalar_strict h _).mp (hs (x i))
  · intro ho t
    have hi := (ho 1).2 (fun _ => t)
    simp only [energy,dot,total,lift,Rat.add_zero] at hi
    exact (scalar_strict h t).mpr hi

private theorem scalar_unit (h : α < β) (t : Rat) :
    0 ≤ (φ t - α*t)*(β*t - φ t) ↔
      normalize α β φ t * normalize α β φ t ≤ t*t := by
  have hp := radius_pos h
  have hd : β = α + 2*radius α β := by have := diameter α β; grind only
  have hi : radius α β * normalize α β φ t = φ t - center α β*t := by
    rw [normalize, ← Rat.mul_assoc, Rat.mul_comm (radius α β),
        Rat.inv_mul_cancel _ (Rat.ne_of_gt hp), Rat.one_mul]
  have he : (φ t - α*t)*(β*t - φ t) =
      radius α β * radius α β * (t*t - normalize α β φ t * normalize α β φ t) := by
    unfold center at hi
    grind only
  rw [he]
  constructor
  · intro ht
    apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos hp hp)
    grind only
  · intro ht
    have := Rat.mul_le_mul_of_nonneg_left ht (sq (radius α β))
    grind only

theorem sector_iff_unit_gain (h : α < β) :
    Sector α β φ ↔ ∀ n, Gain (n := n) (lift (normalize α β φ)) 1 := by
  constructor
  · intro hs n
    refine ⟨by decide, fun x => ?_⟩
    rw [Rat.one_mul, Rat.one_mul]
    exact total_le fun i => (scalar_unit h _).mp (hs (x i))
  · intro ho t
    have hi := (ho 1).2 (fun _ => t)
    simp only [energy,dot,total,lift,Rat.add_zero,Rat.one_mul] at hi
    exact (scalar_unit h t).mpr hi


/-- Equality of plant graphs under the affine input transformation
v = (u + c*y)/r. This specifies precisely what well-defined transformed
operator is required in each stability theorem. -/
def Transform (G H : System n) (c r : Rat) : Prop :=
  ∀ u y, y = G u ↔ y = H (scale r⁻¹ (add u (scale c y)))

def Lure (G : System n) (φ : Rat → Rat) (d y : Signal n) : Prop :=
  y = G (sub d (lift φ y))

variable {G H : System n} {d y : Signal n}

theorem shift_loop_iff (tr : Transform G H α 1) :
    Lure G φ d y ↔ Lure H (shift α φ) d y := by
  have he : scale (1 : Rat)⁻¹ (add (sub d (lift φ y)) (scale α y)) =
      sub d (lift (shift α φ) y) := by
    funext i
    simp only [scale,add,sub,lift,shift,show (1 : Rat)⁻¹ = 1 by simpa only [Rat.mul_one] using Rat.inv_mul_cancel 1 (by decide)]
    grind only
  unfold Lure
  rw [tr, he]

theorem normalize_loop_iff (tr : Transform G H (center α β) (radius α β)) :
    Lure G φ d y ↔ Lure H (normalize α β φ) (scale (radius α β)⁻¹ d) y := by
  have he : scale (radius α β)⁻¹ (add (sub d (lift φ y)) (scale (center α β) y)) =
      sub (scale (radius α β)⁻¹ d) (lift (normalize α β φ) y) := by
    funext i
    simp only [scale,add,sub,lift,normalize]
    grind only
  unfold Lure
  rw [tr, he]

theorem circle_passivity {δ : Rat} (h : α < β) (hs : Sector α β φ)
    (tr : Transform G H α 1) (hh : OutputStrict H δ) (loop : Lure G φ d y) :
    δ^2 * energy y ≤ energy d := by
  have he := (shift_loop_iff tr).mp loop
  change y = H (sub d (lift (shift α φ) y)) at he
  have h1 := hh.2 (sub d (lift (shift α φ) y))
  rw [← he, dot_sub, dot_symm (lift _ _)] at h1
  have h2 := strict_passive ((sector_iff_passivity h).mp hs n) y
  apply dissipation_gain hh.1
  grind only

theorem circle_small_gain {g : Rat} (h : α < β) (hs : Sector α β φ)
    (tr : Transform G H (center α β) (radius α β))
    (hh : Gain H g) (hg : g < 1) (loop : Lure G φ d y) :
    (radius α β)^2 * (1-g)^2 * energy y ≤ g^2 * energy d := by
  let r := radius α β
  let u := scale r⁻¹ d
  let F : System n := lift (normalize α β φ)
  have he : y = H (sub u (F y)) := (normalize_loop_iff tr).mp loop
  have fb : Feedback H F u (zero n) (sub u (F y)) y := by
    refine ⟨rfl, ?_⟩
    funext i
    rw [add,zero,Rat.zero_add]
    exact congrFun he i
  have hf : Gain F 1 := (sector_iff_unit_gain h).mp hs n
  have bound := (small_gain hh hf (by rw [Rat.mul_one]; exact hg) fb).2
  rw [Rat.mul_one, energy_zero] at bound
  have ht : (1-g)^2 * energy y ≤ g*g*energy u := by
    rcases bound with b|b
    · grind only
    · have h0 : (1-g)^2 * energy y - g*g*energy u ≤ 0 :=
        sq_compare Rat.le_refl (by grind only)
      grind only
  have hr : scale r u = d := by
    funext i
    simp only [u,scale,← Rat.mul_assoc]
    rw [Rat.mul_comm r, Rat.inv_mul_cancel r (Rat.ne_of_gt (radius_pos h)), Rat.one_mul]
  have q := Rat.mul_le_mul_of_nonneg_left ht (sq r)
  have hq : r*r*energy u = energy d := by rw [← energy_scale, hr]
  have k := congrArg (fun t => g*g*t) hq
  change r^2 * (1-g)^2 * energy y ≤ g^2 * energy d
  grind only

end SmallGainPassivityControl

#print axioms SmallGainPassivityControl.energy_nonneg
#print axioms SmallGainPassivityControl.energy_eq_zero
#print axioms SmallGainPassivityControl.cauchy_schwarz
#print axioms SmallGainPassivityControl.triangle_squared
#print axioms SmallGainPassivityControl.weighted_young
#print axioms SmallGainPassivityControl.signal_young
#print axioms SmallGainPassivityControl.bound_iff_weighted
#print axioms SmallGainPassivityControl.small_gain
#print axioms SmallGainPassivityControl.stacked_small_gain
#print axioms SmallGainPassivityControl.gain_scale
#print axioms SmallGainPassivityControl.extremal_feedback
#print axioms SmallGainPassivityControl.universal_gain_iff
#print axioms SmallGainPassivityControl.strict_passive
#print axioms SmallGainPassivityControl.dissipation_gain
#print axioms SmallGainPassivityControl.power_identity
#print axioms SmallGainPassivityControl.passivity_feedback
#print axioms SmallGainPassivityControl.passivity_gain
#print axioms SmallGainPassivityControl.two_strict_gain
#print axioms SmallGainPassivityControl.passivity_sharp
#print axioms SmallGainPassivityControl.example_passivity
#print axioms SmallGainPassivityControl.example_well_posed
#print axioms SmallGainPassivityControl.passivity_unbounded
#print axioms SmallGainPassivityControl.sector_iff_passivity
#print axioms SmallGainPassivityControl.sector_iff_unit_gain
#print axioms SmallGainPassivityControl.shift_loop_iff
#print axioms SmallGainPassivityControl.normalize_loop_iff
#print axioms SmallGainPassivityControl.circle_passivity
#print axioms SmallGainPassivityControl.circle_small_gain
