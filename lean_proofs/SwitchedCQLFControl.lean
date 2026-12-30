import Std

/-!
# Rational common quadratic Lyapunov functions in dimension two

The two pencils can be tested without eigenvalues or square roots.
The sufficiency proof produces a rational matrix by a finite case distinction.
-/
namespace SwitchedCQLF

structure Mat where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  deriving DecidableEq, Repr

namespace Mat

def tr (A : Mat) := A.a + A.d
def det (A : Mat) := A.a * A.d - A.b * A.c
def transpose (A : Mat) : Mat := ⟨A.a, A.c, A.b, A.d⟩
def add (A B : Mat) : Mat := ⟨A.a+B.a, A.b+B.b, A.c+B.c, A.d+B.d⟩
def scale (A : Mat) (r : Rat) : Mat := ⟨r*A.a, r*A.b, r*A.c, r*A.d⟩
def mul (A B : Mat) : Mat :=
  ⟨A.a*B.a + A.b*B.c, A.a*B.b + A.b*B.d,
   A.c*B.a + A.d*B.c, A.c*B.b + A.d*B.d⟩
def adj (A : Mat) : Mat := ⟨A.d, -A.b, -A.c, A.a⟩
def inv (A : Mat) := A.adj.scale A.det⁻¹
def pencil (A B : Mat) (r : Rat) := A.add (B.scale r)
def Symmetric (P : Mat) : Prop := P.b = P.c
def quad (P : Mat) (x y : Rat) := x * (P.a*x + P.b*y) + y * (P.c*x + P.d*y)
def PD (P : Mat) : Prop := P.Symmetric ∧ 0 < P.a ∧ 0 < P.det
def Hurwitz (A : Mat) : Prop := A.tr < 0 ∧ 0 < A.det
def lyap (A P : Mat) := ((A.transpose.mul P).add (P.mul A)).scale (-1)

end Mat

open Mat

def Cert (A B P : Mat) : Prop := P.PD ∧ (A.lyap P).PD ∧ (B.lyap P).PD
def CQLF (A B : Mat) : Prop := ∃ P, Cert A B P
def StablePencil (A B : Mat) : Prop := ∀ r : Rat, 0 < r → (A.pencil B r).Hurwitz

private theorem sqpos {x : Rat} (h : x ≠ 0) : 0 < x^2 := by
  by_cases hx : 0 < x
  · exact Rat.pow_pos hx
  · have h' : 0 < -x := by grind
    rw [show x^2 = (-x)^2 by grind]
    exact Rat.pow_pos h'

private theorem sqnn (x : Rat) : 0 ≤ x^2 := by
  by_cases h : x = 0
  · rw [h]; decide
  · exact Rat.le_of_lt (sqpos h)

private theorem plusPos {x y : Rat} (hx : 0 < x) (hy : 0 ≤ y) : 0 < x+y := by grind

theorem inverse_correct (A : Mat) (h : A.det ≠ 0) :
    A.mul A.inv = ⟨1,0,0,1⟩ ∧ A.inv.mul A = ⟨1,0,0,1⟩ := by
  have hi := Rat.inv_mul_cancel _ h
  unfold det at hi
  simp only [mul, inv, scale, adj, det, Mat.mk.injEq]
  grind only

/-- The strict Sylvester test, in both directions, using only rational vectors. -/
theorem pd_iff_quad {P : Mat} (hs : P.Symmetric) :
    P.PD ↔ ∀ x y : Rat, x ≠ 0 ∨ y ≠ 0 → 0 < P.quad x y := by
  unfold Symmetric at hs
  constructor
  · rintro ⟨_, ha, hd⟩ x y h
    have he : P.a * P.quad x y = (P.a*x+P.b*y)^2 + P.det * y^2 := by
      unfold quad det
      rw [hs]
      grind only
    apply (Rat.mul_pos_iff_of_pos_left ha).mp
    rw [he]
    by_cases hy : y = 0
    · have hx : x ≠ 0 := by grind
      have hax : P.a*x ≠ 0 := fun hz => (Rat.mul_eq_zero.mp hz).elim (Rat.ne_of_gt ha) hx
      rw [hy, show P.a*x+P.b*0 = P.a*x by grind]
      exact plusPos (sqpos hax) (Rat.mul_nonneg (Rat.le_of_lt hd) (sqnn _))
    · rw [Rat.add_comm]
      exact plusPos (Rat.mul_pos hd (sqpos hy)) (sqnn _)
  · intro h
    have ha := h 1 0 (by decide)
    simp only [quad, Rat.mul_zero, Rat.mul_one, Rat.one_mul, Rat.zero_mul, Rat.add_zero] at ha
    refine ⟨hs, ha, (Rat.mul_pos_iff_of_pos_left ha).mp ?_⟩
    have he : P.a * P.det = P.quad (-P.b) P.a := by
      unfold quad det
      rw [hs]
      grind only
    rw [he]
    exact h _ _ (.inr (Rat.ne_of_gt ha))

private theorem lyap_sym (A : Mat) {P : Mat} (hs : P.Symmetric) :
    (A.lyap P).Symmetric := by
  unfold Symmetric at *
  simp only [lyap, scale, add, mul, transpose, hs]
  grind only

/-- The skew part of PA accounts for the entire determinant deficit. -/
theorem lyap_det (A : Mat) {P : Mat} (hs : P.Symmetric) :
    (A.lyap P).det = 4*A.det*P.det -
      (P.a*A.b + P.b*(A.d-A.a) - P.d*A.c)^2 := by
  unfold Symmetric at hs
  simp only [lyap, scale, add, mul, transpose, det, hs]
  grind only

private theorem lyap_sign {A P : Mat} (hp : P.PD) (hd : 0 < (A.lyap P).det) :
    0 < (-2*A.tr*P.det*P.a)*(A.lyap P).a := by
  let L := A.lyap P
  have hid : (-2*A.tr*P.det*P.a)*L.a =
      P.det * L.a^2 + L.det * P.a^2 + (P.b*L.a - P.a*L.b)^2 := by
    have hh := hp.1
    unfold Symmetric at hh
    simp only [L, lyap, scale, add, mul, transpose, det, tr, hh]
    grind only
  rw [hid]
  apply plusPos _ (sqnn _)
  rw [Rat.add_comm]
  exact plusPos (Rat.mul_pos hd (Rat.pow_pos hp.2.1))
    (Rat.mul_nonneg (Rat.le_of_lt hp.2.2) (sqnn _))

private theorem lyap_PD {A P : Mat} (ht : A.tr < 0) (hp : P.PD)
    (hd : 0 < (A.lyap P).det) : (A.lyap P).PD := by
  have h1 : 0 < -2*A.tr := by grind
  have h2 := Rat.mul_pos (Rat.mul_pos h1 hp.2.2) hp.2.1
  exact ⟨lyap_sym A hp.1, (Rat.mul_pos_iff_of_pos_left h2).mp (lyap_sign hp hd), hd⟩

private theorem det_pos_of_lyap {A P : Mat} (hp : P.PD) (h : (A.lyap P).PD) :
    0 < A.det := by
  have hd := h.2.2
  rw [lyap_det A hp.1] at hd
  have h1 : 0 < 4*A.det*P.det := by
    have := sqnn (P.a*A.b + P.b*(A.d-A.a) - P.d*A.c)
    grind only
  exact (Rat.mul_pos_iff_of_pos_left (show (0:Rat) < 4 by decide)).mp
    ((Rat.mul_pos_iff_of_pos_right hp.2.2).mp h1)


theorem hurwitz_of_lyap {A P : Mat} (hp : P.PD) (h : (A.lyap P).PD) : A.Hurwitz := by
  have h₁ := (Rat.mul_pos_iff_of_pos_right h.2.1).mp (lyap_sign hp h.2.2)
  have h₂ := (Rat.mul_pos_iff_of_pos_right hp.2.1).mp h₁
  have h₃ := (Rat.mul_pos_iff_of_pos_right hp.2.2).mp h₂
  exact ⟨by grind only, det_pos_of_lyap hp h⟩

private theorem tr_adj (B : Mat) : B.adj.tr = B.tr := by
  simp only [adj, tr]; grind only

private theorem det_adj (B : Mat) : B.adj.det = B.det := by
  simp only [adj, det]; grind only

private theorem adj_adj (B : Mat) : B.adj.adj = B := by
  simp only [adj, Rat.neg_neg]

private theorem hurwitz_adj {B : Mat} (hb : B.Hurwitz) : B.adj.Hurwitz := by
  rw [Hurwitz, tr_adj, det_adj]
  exact hb

private theorem adj_cert {A B P : Mat} (hb : B.Hurwitz) (h : Cert A B P) :
    Cert A B.adj P := by
  refine ⟨h.1, h.2.1, lyap_PD (hurwitz_adj hb).1 h.1 ?_⟩
  have he : (B.adj.lyap P).det = (B.lyap P).det := by
    rw [lyap_det _ h.1.1, lyap_det _ h.1.1, det_adj]
    simp only [adj]
    grind only
  rw [he]
  exact h.2.2.2.2

private theorem pencil_trace {A B : Mat} (ha : A.Hurwitz) (hb : B.Hurwitz)
    {r : Rat} (hr : 0 < r) : (A.pencil B r).tr < 0 := by
  have ht : (A.pencil B r).tr = A.tr + r*B.tr := by
    simp only [pencil, tr, add, scale]
    grind only
  rw [ht]
  have := (Rat.mul_neg_iff_of_pos_left hr).mpr hb.1
  have := ha.1
  grind only

private theorem stable_of_cert {A B P : Mat} (ha : A.Hurwitz) (hb : B.Hurwitz)
    (h : Cert A B P) : StablePencil A B := by
  intro r hr
  refine ⟨pencil_trace ha hb hr, det_pos_of_lyap h.1 ?_⟩
  apply (pd_iff_quad (lyap_sym _ h.1.1)).mpr
  intro x y hxy
  have he : ((A.pencil B r).lyap P).quad x y =
      (A.lyap P).quad x y + r*(B.lyap P).quad x y := by
    simp only [quad, pencil, lyap, add, scale, mul, transpose]
    grind only
  rw [he]
  exact plusPos ((pd_iff_quad h.2.1.1).mp h.2.1 x y hxy)
    (Rat.le_of_lt (Rat.mul_pos hr ((pd_iff_quad h.2.2.1).mp h.2.2 x y hxy)))

private theorem inverse_pencil {A B : Mat} (hb : B.Hurwitz) :
    StablePencil A B.inv ↔ StablePencil A B.adj := by
  have hi := Rat.inv_mul_cancel _ (Rat.ne_of_gt hb.2)
  have he (r : Rat) : A.pencil B.inv r = A.pencil B.adj (r * B.det⁻¹) := by
    simp only [pencil, inv, scale, add, Rat.mul_assoc]
  constructor
  · intro h r hr
    have hp := h _ (Rat.mul_pos hr hb.2)
    rw [he, show r * B.det * B.det⁻¹ = r by grind only] at hp
    exact hp
  · intro h r hr
    rw [he]
    exact h _ (Rat.mul_pos hr (Rat.inv_pos.mpr hb.2))

theorem pencils_of_cqlf {A B : Mat} (ha : A.Hurwitz) (hb : B.Hurwitz)
    (h : CQLF A B) : StablePencil A B ∧ StablePencil A B.inv := by
  obtain ⟨_, hp⟩ := h
  exact ⟨stable_of_cert ha hb hp,
    (inverse_pencil hb).mpr (stable_of_cert ha (hurwitz_adj hb) (adj_cert hb hp))⟩

/-- Positivity on the positive rational ray. A bad quadratic with positive
end coefficients has a rational witness at its vertex. -/
theorem quadratic_test {a b c : Rat} (ha : 0 < a) (hb : 0 < b) :
    (∀ r : Rat, 0 < r → 0 < a + c*r + b*r^2) ↔
    0 < c ∨ c^2 < 4*a*b := by
  have hb' : 0 < 4*b := by grind
  have hid (r : Rat) : 4*b*(a + c*r + b*r^2) = (2*b*r+c)^2 + (4*a*b-c^2) := by
    grind only
  constructor
  · intro h
    by_cases hc : c < 0
    · right
      have hd : 0 < 2*b := by grind
      let r := -c / (2*b)
      have hr : 0 < r := (Rat.lt_div_iff hd).mpr (by grind)
      have hv : r*(2*b) = -c := Rat.div_mul_cancel (Rat.ne_of_gt hd)
      have hh := Rat.mul_pos hb' (h r hr)
      rw [hid, show 2*b*r+c = 0 by grind only, show (0:Rat)^2 = 0 by decide] at hh
      grind only
    · by_cases hp : 0 < c
      · exact .inl hp
      · right
        have hz : c = 0 := by grind
        rw [hz, show (0:Rat)^2 = 0 by decide]
        exact Rat.mul_pos (Rat.mul_pos (by decide) ha) hb
  · intro h r hr
    rcases h with hc | hc
    · exact plusPos (plusPos ha (Rat.le_of_lt (Rat.mul_pos hc hr)))
        (Rat.le_of_lt (Rat.mul_pos hb (Rat.pow_pos hr)))
    · apply (Rat.mul_pos_iff_of_pos_left hb').mp
      rw [hid, Rat.add_comm]
      exact plusPos ((Rat.lt_iff_sub_pos _ _).mp hc) (sqnn _)

def ProductTest (A B : Mat) : Prop :=
  0 < (A.mul B).tr ∨ (A.mul B).tr^2 < 4*A.det*B.det

/-- This finite pair of tests uses the adjugate to avoid divisions. -/
def Criterion (A B : Mat) : Prop := ProductTest A B ∧ ProductTest A B.adj

theorem pencil_det (A B : Mat) (r : Rat) :
    (A.pencil B r).det = A.det + (A.mul B.adj).tr*r + B.det*r^2 := by
  simp only [pencil, det, mul, adj, tr, scale, add]
  grind only

theorem pencil_iff_test {A B : Mat} (ha : A.Hurwitz) (hb : B.Hurwitz) :
    StablePencil A B ↔ ProductTest A B.adj := by
  rw [ProductTest, det_adj, ← quadratic_test ha.2 hb.2]
  constructor
  · intro h r hr
    rw [← pencil_det]
    exact (h r hr).2
  · intro h r hr
    exact ⟨pencil_trace ha hb hr, by rw [pencil_det]; exact h r hr⟩

theorem pencils_iff_criterion {A B : Mat} (ha : A.Hurwitz) (hb : B.Hurwitz) :
    (StablePencil A B ∧ StablePencil A B.inv) ↔ Criterion A B := by
  rw [inverse_pencil hb, pencil_iff_test ha hb, pencil_iff_test ha (hurwitz_adj hb),
      adj_adj, Criterion, and_comm]


private theorem test_scale {A B : Mat} {r : Rat} (hr : 0 < r) :
    ProductTest A (B.scale r) ↔ ProductTest A B := by
  have he : (A.mul (B.scale r)).tr = r * (A.mul B).tr := by
    simp only [tr, mul, scale]; grind only
  have hd : (B.scale r).det = r^2 * B.det := by
    simp only [det, scale]; grind only
  rw [ProductTest, ProductTest, he, hd, Rat.mul_pos_iff_of_pos_left hr,
      show (r * (A.mul B).tr)^2 = r^2 * (A.mul B).tr^2 by grind only,
      show 4*A.det*(r^2*B.det) = r^2*(4*A.det*B.det) by grind only,
      Rat.mul_lt_mul_left (Rat.pow_pos hr)]

theorem criterion_products {A B : Mat} (hb : B.Hurwitz) :
    Criterion A B ↔ (ProductTest A B ∧ ProductTest A B.inv) := by
  rw [Criterion, inv, test_scale (Rat.inv_pos.mpr hb.2)]

/-! ## The determinant geometry of symmetric forms -/

structure Vec where
  t : Rat
  x : Rat
  y : Rat
  deriving Repr

namespace Vec

def matrix (U : Vec) : Mat := ⟨U.t+U.x, U.y, U.y, U.t-U.x⟩
def dot (U V : Vec) : Rat := U.t*V.t - U.x*V.x - U.y*V.y
def add (U V : Vec) : Vec := ⟨U.t+V.t, U.x+V.x, U.y+V.y⟩
def sm (r : Rat) (U : Vec) : Vec := ⟨r*U.t, r*U.x, r*U.y⟩
def neg (U : Vec) : Vec := sm (-1) U
def unit : Vec := ⟨1,0,0⟩
def weight (U : Vec) := 1 + U.dot U
def margin (U Z : Vec) := U.weight * Z.dot Z - (U.dot Z)^2
def Fits (U V Z : Vec) : Prop := 0 < U.margin Z ∧ 0 < V.margin Z

theorem dot_comm (X Y : Vec) : X.dot Y = Y.dot X := by unfold dot; grind only
theorem dot_add (X Y Z : Vec) : X.dot (Y.add Z) = X.dot Y + X.dot Z := by
  simp only [dot, add]; grind only
theorem add_dot (X Y Z : Vec) : (X.add Y).dot Z = X.dot Z + Y.dot Z := by
  simp only [dot, add]; grind only
theorem dot_sm (X Y : Vec) (r : Rat) : X.dot (sm r Y) = r * X.dot Y := by
  simp only [dot, sm]; grind only
theorem sm_dot (X Y : Vec) (r : Rat) : (sm r X).dot Y = r * X.dot Y := by
  simp only [dot, sm]; grind only
theorem dot_neg (X Y : Vec) : X.dot Y.neg = -(X.dot Y) := by
  rw [neg, dot_sm]; grind only
theorem neg_dot (X Y : Vec) : X.neg.dot Y = -(X.dot Y) := by
  rw [neg, sm_dot]; grind only
theorem weight_neg (X : Vec) : X.neg.weight = X.weight := by
  rw [weight, neg_dot, dot_neg, Rat.neg_neg]; rfl
theorem margin_neg (X Z : Vec) : X.neg.margin Z = X.margin Z := by
  rw [margin, weight_neg, neg_dot, margin]; grind only
theorem neg_form (X Z : Vec) : X.margin Z.neg = X.margin Z := by
  rw [margin, neg_dot, dot_neg, dot_neg, margin]; grind only
theorem det_matrix (X : Vec) : X.matrix.det = X.dot X := by
  simp only [det, matrix, dot]; grind only

theorem norm_pos {X Z : Vec} (hx : 0 < X.weight) (hz : 0 < X.margin Z) :
    0 < Z.dot Z := by
  apply (Rat.mul_pos_iff_of_pos_left hx).mp
  have := sqnn (X.dot Z)
  unfold margin at hz
  grind only

end Vec

/-- The symmetric matrix of this triple is twice the rotated traceless
part of A, divided by minus the trace. -/
def raw (A : Mat) : Vec := ⟨A.b-A.c, -(A.b+A.c), A.a-A.d⟩
def axis (A : Mat) : Vec := Vec.sm (-A.tr)⁻¹ (raw A)

private theorem raw_dot (A B : Mat) :
    (raw A).dot (raw B) = (-A.tr)*(-B.tr) - 2*(A.mul B).tr := by
  simp only [Vec.dot, raw, tr, mul]; grind only

private theorem raw_sq (A : Mat) : (raw A).dot (raw A) = 4*A.det - (-A.tr)^2 := by
  simp only [Vec.dot, raw, tr, det]; grind only

private theorem trace_pos {A : Mat} (ha : A.Hurwitz) : 0 < -A.tr := by
  have := ha.1
  grind only

private theorem axis_weight {A : Mat} (ha : A.Hurwitz) :
    (-A.tr)^2 * (axis A).weight = 4*A.det := by
  rw [Vec.weight, axis, Vec.sm_dot, Vec.dot_sm, raw_sq]
  have := Rat.inv_mul_cancel _ (Rat.ne_of_gt (trace_pos ha))
  grind only

private theorem weight_pos {A : Mat} (ha : A.Hurwitz) : 0 < (axis A).weight := by
  apply (Rat.mul_pos_iff_of_pos_left (Rat.pow_pos (n := 2) (trace_pos ha))).mp
  rw [axis_weight ha]
  exact Rat.mul_pos (by decide) ha.2

private theorem axis_dot {A B : Mat} (ha : A.Hurwitz) (hb : B.Hurwitz) :
    ((-A.tr)*(-B.tr)) * (1 - (axis A).dot (axis B)) = 2*(A.mul B).tr := by
  rw [axis, axis, Vec.sm_dot, Vec.dot_sm, raw_dot]
  have := Rat.inv_mul_cancel _ (Rat.ne_of_gt (trace_pos ha))
  have := Rat.inv_mul_cancel _ (Rat.ne_of_gt (trace_pos hb))
  grind only

theorem lyap_margin {A : Mat} (ha : A.Hurwitz) (Z : Vec) :
    (A.lyap Z.matrix).det = (-A.tr)^2 * (axis A).margin Z := by
  have he : (-A.tr) * (axis A).dot Z =
      Z.matrix.a*A.b + Z.matrix.b*(A.d-A.a) - Z.matrix.d*A.c := by
    rw [axis, Vec.sm_dot, ← Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt (trace_pos ha))]
    simp only [Vec.dot, raw, Vec.matrix]
    grind only
  rw [lyap_det A (show Z.matrix.Symmetric from rfl), ← he, Vec.det_matrix, Vec.margin,
      Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, ← Rat.mul_assoc, axis_weight ha]
  grind only


namespace Vec

def Compatible (X Y : Vec) : Prop :=
  X.dot Y < 1 ∨ (1-X.dot Y)^2 < X.weight*Y.weight

private theorem compat_swap {X Y : Vec} (h : X.Compatible Y) : Y.Compatible X := by
  rw [Compatible, dot_comm Y X, Rat.mul_comm]
  exact h

end Vec

private theorem compatible {A B : Mat} (ha : A.Hurwitz) (hb : B.Hurwitz)
    (h : ProductTest A B) : (axis A).Compatible (axis B) := by
  have hp := Rat.mul_pos (trace_pos ha) (trace_pos hb)
  rcases h with ht | hd
  · left
    apply (Rat.lt_iff_sub_pos _ _).mpr
    apply (Rat.mul_pos_iff_of_pos_left hp).mp
    rw [axis_dot ha hb]
    exact Rat.mul_pos (by decide) ht
  · right
    apply (Rat.mul_lt_mul_left (Rat.pow_pos (n := 2) hp)).mp
    rw [show ∀ x y : Rat, x^2*y^2 = (x*y)^2 by intros; grind only,
        axis_dot ha hb,
        show ∀ x y u v : Rat, (x*y)^2*(u*v) = (x^2*u)*(y^2*v) by intros; grind only,
        axis_weight ha, axis_weight hb]
    have hh := Rat.mul_lt_mul_of_pos_left hd (show (0:Rat) < 4 by decide)
    rw [show ∀ t : Rat, (2*t)^2 = 4*t^2 by intros; grind only,
        show 4*A.det*(4*B.det) = 4*(4*A.det*B.det) by grind only]
    exact hh

private theorem axis_adj (B : Mat) : axis B.adj = (axis B).neg := by
  rw [axis, tr_adj, axis]
  simp only [Vec.sm, Vec.neg, raw, adj, Vec.mk.injEq]
  grind only

namespace Vec

/-- When the Gram determinant test is strict, the two margins at X+Y
are equal, so there is no optimization step. -/
private theorem sum_fits {X Y : Vec} (h : (1-X.dot Y)^2 < X.weight*Y.weight) :
    Fits X Y (X.add Y) := by
  have h₁ : X.margin (X.add Y) = X.weight*Y.weight - (1-X.dot Y)^2 := by
    simp only [margin, weight, add_dot, dot_add, dot_comm Y X]
    grind only
  have h₂ : Y.margin (X.add Y) = X.weight*Y.weight - (1-X.dot Y)^2 := by
    simp only [margin, weight, add_dot, dot_add, dot_comm Y X]
    grind only
  rw [Fits, h₁, h₂]
  exact ⟨(Rat.lt_iff_sub_pos _ _).mp h, (Rat.lt_iff_sub_pos _ _).mp h⟩

private theorem unit_sq : unit.dot unit = 1 := by
  simp only [dot, unit]
  grind only

def nullForm (X Y : Vec) : Vec :=
  (unit.add (sm (unit.dot X) X)).add (sm (unit.dot Y) Y)

private theorem null_fits {X Y : Vec} (hx : X.weight = 1) (hy : Y.weight = 1)
    (hc : X.dot Y = 0) : Fits X Y (nullForm X Y) := by
  have hxx : X.dot X = 0 := by unfold weight at hx; grind only
  have hyy : Y.dot Y = 0 := by unfold weight at hy; grind only
  have h₁ : X.margin (nullForm X Y) = 1 + (unit.dot X)^2 + 2*(unit.dot Y)^2 := by
    simp only [margin, hx, nullForm, add_dot, dot_add, sm_dot, dot_sm,
      dot_comm Y X, dot_comm X unit, dot_comm Y unit, hc, hxx, hyy, unit_sq]
    grind only
  have h₂ : Y.margin (nullForm X Y) = 1 + (unit.dot Y)^2 + 2*(unit.dot X)^2 := by
    simp only [margin, hy, nullForm, add_dot, dot_add, sm_dot, dot_sm,
      dot_comm Y X, dot_comm X unit, dot_comm Y unit, hc, hxx, hyy, unit_sq]
    grind only
  rw [Fits, h₁, h₂]
  have := sqnn (unit.dot X)
  have := sqnn (unit.dot Y)
  grind only

/-- Scaled projection of U to the plane orthogonal to Y. -/
def proj (Y U : Vec) : Vec :=
  (sm (1-Y.weight) U).add (sm (U.dot Y) Y)

private theorem proj_ortho (Y U : Vec) : Y.dot (Y.proj U) = 0 := by
  simp only [proj, dot_add, dot_sm, weight, dot_comm U Y]
  grind only

private theorem proj_dot (Y U V : Vec) :
    (Y.proj U).dot (Y.proj V) =
      (1-Y.weight)*((1-Y.weight)*(U.dot V) + U.dot Y * V.dot Y) := by
  rw [proj, add_dot, sm_dot, sm_dot, proj_ortho, proj, dot_add, dot_sm, dot_sm]
  grind only

private theorem proj_unit {Y : Vec} (hh : 0 < 1-Y.weight) :
    0 < (Y.proj unit).dot (Y.proj unit) := by
  rw [proj_dot, unit_sq, Rat.mul_one]
  have h := sqnn (unit.dot Y)
  rw [Rat.pow_succ, Rat.pow_one] at h
  exact Rat.mul_pos hh (plusPos hh h)

def gap (X Y : Vec) := (1-Y.weight) - (X.dot Y)^2

def projectedForm (X Y : Vec) : Vec :=
  let V := Y.proj unit
  let W := Y.proj X
  (sm (X.gap Y) V).add (sm (X.dot V) W)

private theorem projected_ortho (X Y : Vec) : Y.dot (projectedForm X Y) = 0 := by
  simp only [projectedForm, dot_add, dot_sm, proj_ortho, Rat.mul_zero, Rat.add_zero]

private theorem projected_margin (X Y : Vec) :
    X.margin (projectedForm X Y) =
      X.weight * X.gap Y * (X.gap Y * (Y.proj unit).dot (Y.proj unit) +
        (1-Y.weight) * (X.dot (Y.proj unit))^2) := by
  let V := Y.proj unit
  let W := Y.proj X
  have h₁ : X.dot W = (1-Y.weight)*X.weight - X.gap Y := by
    simp only [W, proj, dot_add, dot_sm, gap, weight]
    grind only
  have h₂ : W.dot W = (1-Y.weight)*(X.dot W) := by
    change (Y.proj X).dot (Y.proj X) = (1-Y.weight)*(X.dot (Y.proj X))
    rw [proj_dot, proj, dot_add, dot_sm, dot_sm]
  have h₃ : W.dot V = (1-Y.weight)*(X.dot V) := by
    change (Y.proj X).dot (Y.proj unit) = (1-Y.weight)*(X.dot (Y.proj unit))
    rw [proj_dot, proj, dot_add, dot_sm, dot_sm]
    grind only
  change X.margin ((sm (X.gap Y) V).add (sm (X.dot V) W)) =
    X.weight * X.gap Y * (X.gap Y * V.dot V + (1-Y.weight)*(X.dot V)^2)
  simp only [margin, add_dot, dot_add, sm_dot, dot_sm, dot_comm V W, h₂, h₃, h₁]
  grind only

private theorem projected_fits {X Y : Vec} (hx : 0 < X.weight) (hy : 0 < Y.weight)
    (hh : 0 < 1-Y.weight) (hg : 0 < X.gap Y) : Fits X Y (projectedForm X Y) := by
  have hm : 0 < X.margin (projectedForm X Y) := by
    rw [projected_margin]
    exact Rat.mul_pos (Rat.mul_pos hx hg) (plusPos (Rat.mul_pos hg (proj_unit hh))
      (Rat.mul_nonneg (Rat.le_of_lt hh) (sqnn _)))
  refine ⟨hm, ?_⟩
  rw [margin, projected_ortho, show (0:Rat)^2 = 0 by decide]
  have := Rat.mul_pos hy (norm_pos hx hm)
  grind only


/-- Assumes weights are ordered and the inner product is nonnegative. -/
def orderedForm (X Y : Vec) : Vec :=
  if (1-X.dot Y)^2 < X.weight*Y.weight then X.add Y
  else if Y.weight = 1 then nullForm X Y
  else projectedForm X Y

private theorem small_weight {a b c : Rat} (hc : c < 1) (ho : b ≤ a)
    (h : ¬ (1-c)^2 < a*b) : b ≤ 1-c := by
  by_cases hb : b ≤ 1-c
  · exact hb
  have hb' : 1-c < b := by grind only
  have h₁ := Rat.mul_lt_mul_of_pos_left hb' (show 0 < 1-c by grind only)
  have h₂ := Rat.mul_lt_mul_of_pos_right (show 1-c < a by grind only)
    (show 0 < b by grind only)
  rw [Rat.pow_succ, Rat.pow_one] at h
  grind only

private theorem ordered_fits {X Y : Vec} (hx : 0 < X.weight) (hy : 0 < Y.weight)
    (ho : Y.weight ≤ X.weight) (hc : 0 ≤ X.dot Y) (h : X.Compatible Y) :
    Fits X Y (orderedForm X Y) := by
  unfold orderedForm
  split
  · exact sum_fits (by assumption)
  · rename_i hd
    have hc' := h.resolve_right hd
    have hb := small_weight hc' ho hd
    split
    · rename_i he
      have hz : X.dot Y = 0 := by grind only
      rw [he, hz, Rat.mul_one, show ((1:Rat)-0)^2 = 1 by decide +kernel] at hd
      exact null_fits (by grind only) he hz
    · have hh : 0 < 1-Y.weight := by grind only
      apply projected_fits hx hy hh
      unfold gap
      have h₁ := Rat.mul_le_mul_of_nonneg_right (show X.dot Y ≤ 1-Y.weight by grind only) hc
      have h₂ := Rat.mul_lt_mul_of_pos_left hc' hh
      rw [Rat.mul_one] at h₂
      rw [Rat.pow_succ, Rat.pow_one]
      grind only

def alignedForm (X Y : Vec) : Vec :=
  if Y.weight ≤ X.weight then orderedForm X Y else orderedForm Y X

private theorem aligned_fits {X Y : Vec} (hx : 0 < X.weight) (hy : 0 < Y.weight)
    (hc : 0 ≤ X.dot Y) (h : X.Compatible Y) :
    Fits X Y (alignedForm X Y) := by
  unfold alignedForm
  split
  · exact ordered_fits hx hy (by assumption) hc h
  · rw [dot_comm] at hc
    exact And.symm (ordered_fits hy hx (by grind only) hc (compat_swap h))

def form (X Y : Vec) : Vec :=
  if 0 ≤ X.dot Y then alignedForm X Y else alignedForm X Y.neg

theorem form_fits {X Y : Vec} (hx : 0 < X.weight) (hy : 0 < Y.weight)
    (h : X.Compatible Y) (h' : X.Compatible Y.neg) :
    Fits X Y (form X Y) := by
  unfold form
  split
  · exact aligned_fits hx hy (by assumption) h
  · have hz : 0 ≤ X.dot Y.neg := by rw [dot_neg]; grind only
    have hh := aligned_fits hx (show 0 < Y.neg.weight by rw [weight_neg]; exact hy) hz h'
    rw [Fits, margin_neg] at hh
    exact hh

def oriented (Z : Vec) : Vec := if 0 < Z.matrix.a then Z else Z.neg

private theorem oriented_pd {Z : Vec} (hz : 0 < Z.dot Z) : Z.oriented.matrix.PD := by
  have hd : 0 < Z.matrix.det := by rw [det_matrix]; exact hz
  have hn : Z.matrix.a ≠ 0 := by
    intro he
    have hb : Z.matrix.b = Z.matrix.c := rfl
    rw [det, he, Rat.zero_mul, hb] at hd
    have hnn := sqnn Z.matrix.c
    rw [Rat.pow_succ, Rat.pow_one] at hnn
    grind only
  unfold oriented
  split
  · exact ⟨rfl, by assumption, hd⟩
  · have he : Z.neg.matrix.a = -Z.matrix.a := by
      simp only [matrix, neg, sm]; grind only
    refine ⟨rfl, ?_, ?_⟩
    · rw [he]; grind only
    · rw [det_matrix, neg_dot, dot_neg, Rat.neg_neg]
      exact hz

private theorem orient_margin (X Z : Vec) : X.margin Z.oriented = X.margin Z := by
  unfold oriented
  split
  · rfl
  · exact neg_form X Z

end Vec

/-- A total rational algorithm. The criterion below says exactly when the
returned matrix certifies the given Hurwitz pair. -/
def synthesize (A B : Mat) : Mat := (Vec.form (axis A) (axis B)).oriented.matrix

private theorem lyap_of_margin {A : Mat} {Z : Vec} (ha : A.Hurwitz)
    (hp : Z.oriented.matrix.PD) (hm : 0 < (axis A).margin Z) :
    (A.lyap Z.oriented.matrix).PD := by
  apply lyap_PD ha.1 hp
  rw [lyap_margin ha, Vec.orient_margin]
  exact Rat.mul_pos (Rat.pow_pos (trace_pos ha)) hm

theorem synthesize_correct {A B : Mat} (ha : A.Hurwitz) (hb : B.Hurwitz)
    (h : Criterion A B) : Cert A B (synthesize A B) := by
  have h₁ := compatible ha hb h.1
  have h₂ := compatible ha (hurwitz_adj hb) h.2
  rw [axis_adj] at h₂
  have hm := Vec.form_fits (weight_pos ha) (weight_pos hb) h₁ h₂
  have hp := Vec.oriented_pd (Vec.norm_pos (weight_pos ha) hm.1)
  exact ⟨hp, lyap_of_margin ha hp hm.1, lyap_of_margin hb hp hm.2⟩

theorem cqlf_iff_criterion {A B : Mat} (ha : A.Hurwitz) (hb : B.Hurwitz) :
    CQLF A B ↔ Criterion A B :=
  ⟨fun h => (pencils_iff_criterion ha hb).mp (pencils_of_cqlf ha hb h),
   fun h => ⟨_, synthesize_correct ha hb h⟩⟩

theorem cqlf_iff_products {A B : Mat} (ha : A.Hurwitz) (hb : B.Hurwitz) :
    CQLF A B ↔ (ProductTest A B ∧ ProductTest A B.inv) :=
  (cqlf_iff_criterion ha hb).trans (criterion_products hb)

/-- Shorten–Narendra pencil criterion over the rationals. -/
theorem shorten_narendra {A B : Mat} (ha : A.Hurwitz) (hb : B.Hurwitz) :
    CQLF A B ↔ (StablePencil A B ∧ StablePencil A B.inv) :=
  (cqlf_iff_criterion ha hb).trans (pencils_iff_criterion ha hb).symm


private theorem inv_hurwitz {B : Mat} (hb : B.Hurwitz) : B.inv.Hurwitz := by
  have ht : B.inv.tr = B.det⁻¹ * B.adj.tr := by
    simp only [inv, scale, tr]; grind only
  have hd : B.inv.det = (B.det⁻¹)^2 * B.adj.det := by
    simp only [inv, scale, det]; grind only
  have hi := Rat.inv_pos.mpr hb.2
  rw [Hurwitz, ht, hd, tr_adj, det_adj]
  exact ⟨(Rat.mul_neg_iff_of_pos_left hi).mpr hb.1, Rat.mul_pos (Rat.pow_pos hi) hb.2⟩

private theorem stable_iff_det {A B : Mat} (ha : A.Hurwitz) (hb : B.Hurwitz) :
    StablePencil A B ↔ ∀ r : Rat, 0 < r → 0 < (A.pencil B r).det :=
  ⟨fun h r hr => (h r hr).2, fun h r hr => ⟨pencil_trace ha hb hr, h r hr⟩⟩

theorem cqlf_iff_determinants {A B : Mat} (ha : A.Hurwitz) (hb : B.Hurwitz) :
    CQLF A B ↔ ∀ r : Rat, 0 < r →
      0 < (A.pencil B r).det ∧ 0 < (A.pencil B.inv r).det := by
  rw [shorten_narendra ha hb, stable_iff_det ha hb, stable_iff_det ha (inv_hurwitz hb)]
  exact ⟨fun h r hr => ⟨h.1 r hr, h.2 r hr⟩,
    fun h => ⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2⟩⟩

/-- No stability hypotheses are needed when the Hurwitz tests are included. -/
theorem complete_criterion (A B : Mat) :
    CQLF A B ↔ A.Hurwitz ∧ B.Hurwitz ∧ Criterion A B := by
  constructor
  · rintro ⟨P, h⟩
    have ha := hurwitz_of_lyap h.1 h.2.1
    have hb := hurwitz_of_lyap h.1 h.2.2
    exact ⟨ha, hb, (cqlf_iff_criterion ha hb).mp ⟨P, h⟩⟩
  · rintro ⟨ha, hb, hc⟩
    exact ⟨_, synthesize_correct ha hb hc⟩

instance (A : Mat) : Decidable A.Hurwitz := by unfold Hurwitz; infer_instance
instance (A B : Mat) : Decidable (Criterion A B) := by
  unfold Criterion ProductTest
  infer_instance

/-- Executable exact solver for all input pairs. -/
def solve (A B : Mat) : Option Mat :=
  if A.Hurwitz ∧ B.Hurwitz ∧ Criterion A B then some (synthesize A B) else none

theorem solve_sound {A B P : Mat} (h : solve A B = some P) : Cert A B P := by
  unfold solve at h
  split at h
  · rename_i ht
    cases h
    exact synthesize_correct ht.1 ht.2.1 ht.2.2
  · contradiction

theorem solve_none_iff (A B : Mat) : solve A B = none ↔ ¬ CQLF A B := by
  rw [complete_criterion]
  simp [solve]

/-! ## A convex Hurwitz segment without a common quadratic -/

def shearA : Mat := ⟨-1,3,0,-1⟩
def shearB : Mat := ⟨-1,0,-3,-1⟩
def segment (A B : Mat) (t : Rat) : Mat := (A.scale (1-t)).add (B.scale t)

theorem shear_hull (t : Rat) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (segment shearA shearB t).Hurwitz := by
  have htr : (segment shearA shearB t).tr = -2 := by
    simp only [tr, segment, add, scale, shearA, shearB]; grind only
  have hdet : (segment shearA shearB t).det = 1 + 9*t*(1-t) := by
    simp only [det, segment, add, scale, shearA, shearB]; grind only
  rw [Hurwitz, htr, hdet]
  exact ⟨by decide, plusPos (by decide) (Rat.mul_nonneg
    (Rat.mul_nonneg (by decide) ht) (by grind only))⟩

theorem shear_obstruction : (shearA.pencil shearB.inv 1).det = -5 ∧
    ¬ (shearA.pencil shearB.inv 1).Hurwitz := by
  have h : (shearA.pencil shearB.inv 1).det = -5 := by decide +kernel
  exact ⟨h, fun hh => by have := hh.2; rw [h] at this; exact (by decide : ¬ (0:Rat) < -5) this⟩

theorem convex_hull_counterexample :
    shearA.Hurwitz ∧ shearB.Hurwitz ∧ StablePencil shearA shearB ∧
    (∀ t : Rat, 0 ≤ t → t ≤ 1 → (segment shearA shearB t).Hurwitz) ∧
    ¬ (shearA.pencil shearB.inv 1).Hurwitz ∧ ¬ CQLF shearA shearB := by
  have ha : shearA.Hurwitz := by decide +kernel
  have hb : shearB.Hurwitz := by decide +kernel
  have hh : ProductTest shearA shearB.adj := by unfold ProductTest; decide +kernel
  exact ⟨ha, hb, (pencil_iff_test ha hb).mpr hh, shear_hull, shear_obstruction.2,
    fun h => shear_obstruction.2 ((pencils_of_cqlf ha hb h).2 1 (by decide))⟩


/-- Reducing the lower shear from three to one makes the pair admissible.
The algorithm returns the diagonal form x² + 3y². -/
theorem synthesis_example :
    solve shearA ⟨-1,0,-1,-1⟩ = some ⟨1,0,0,3⟩ ∧ solve shearA shearB = none := by
  decide +kernel

#print axioms inverse_correct
#print axioms pd_iff_quad
#print axioms lyap_det
#print axioms hurwitz_of_lyap
#print axioms pencils_of_cqlf
#print axioms quadratic_test
#print axioms pencil_det
#print axioms pencil_iff_test
#print axioms pencils_iff_criterion
#print axioms criterion_products
#print axioms Vec.dot_comm
#print axioms Vec.dot_add
#print axioms Vec.add_dot
#print axioms Vec.dot_sm
#print axioms Vec.sm_dot
#print axioms Vec.dot_neg
#print axioms Vec.neg_dot
#print axioms Vec.weight_neg
#print axioms Vec.margin_neg
#print axioms Vec.neg_form
#print axioms Vec.det_matrix
#print axioms Vec.norm_pos
#print axioms lyap_margin
#print axioms Vec.form_fits
#print axioms synthesize_correct
#print axioms cqlf_iff_criterion
#print axioms cqlf_iff_products
#print axioms shorten_narendra
#print axioms cqlf_iff_determinants
#print axioms complete_criterion
#print axioms solve_sound
#print axioms solve_none_iff
#print axioms shear_hull
#print axioms shear_obstruction
#print axioms convex_hull_counterexample
#print axioms synthesis_example

end SwitchedCQLF

