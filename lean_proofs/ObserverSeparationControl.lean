import Std

/-!
# Luenberger separation and the two-dimensional Stein equation

All plant data, controller and observer gains, and synthesized Lyapunov
matrices are rational. Characteristic polynomials are stored by their
coefficients. The spectral statement tests complex roots over arbitrary
linearly ordered commutative rings extending the rationals.
-/

namespace ObserverSeparationControl

set_option maxHeartbeats 1000000

structure Vec where
  x : Rat
  y : Rat
  deriving DecidableEq, Repr

def origin : Vec := ⟨0,0⟩
def Vec.add (u v : Vec) : Vec := ⟨u.x + v.x, u.y + v.y⟩
def Vec.sub (u v : Vec) : Vec := ⟨u.x - v.x, u.y - v.y⟩
def Vec.scale (u : Vec) (r : Rat) : Vec := ⟨r*u.x, r*u.y⟩
def Vec.dot (u v : Vec) : Rat := u.x*v.x + u.y*v.y
def Vec.normSq (u : Vec) := u.x^2 + u.y^2

structure Mat where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  deriving DecidableEq, Repr

def eye : Mat := ⟨1,0,0,1⟩
def nullMat : Mat := ⟨0,0,0,0⟩
def outer (B K : Vec) : Mat := ⟨B.x*K.x, B.x*K.y, B.y*K.x, B.y*K.y⟩

namespace Mat
def add (A B : Mat) : Mat := ⟨A.a+B.a, A.b+B.b, A.c+B.c, A.d+B.d⟩
def sub (A B : Mat) : Mat := ⟨A.a-B.a, A.b-B.b, A.c-B.c, A.d-B.d⟩
def scale (A : Mat) (r : Rat) : Mat := ⟨r*A.a, r*A.b, r*A.c, r*A.d⟩
def mul (A B : Mat) : Mat :=
  ⟨A.a*B.a+A.b*B.c, A.a*B.b+A.b*B.d, A.c*B.a+A.d*B.c, A.c*B.b+A.d*B.d⟩
def transpose (A : Mat) : Mat := ⟨A.a,A.c,A.b,A.d⟩
def act (A : Mat) (x : Vec) : Vec := ⟨A.a*x.x+A.b*x.y,A.c*x.x+A.d*x.y⟩
def tr (A : Mat) := A.a+A.d
def det (A : Mat) := A.a*A.d-A.b*A.c
def quad (P : Mat) (x : Vec) := x.dot (P.act x)
def pull (P A : Mat) := (A.transpose.mul P).mul A
def Sym (P : Mat) := P.b = P.c
def PD (P : Mat) := P.Sym ∧ ∀ x, x ≠ origin → 0 < P.quad x
end Mat

/-- Block order is top left, top right, bottom left, bottom right. -/
structure Mat4 where
  U : Mat
  V : Mat
  W : Mat
  X : Mat
  deriving DecidableEq, Repr

def id4 : Mat4 := ⟨eye,nullMat,nullMat,eye⟩
def Mat4.mul (P Q : Mat4) : Mat4 :=
  ⟨(P.U.mul Q.U).add (P.V.mul Q.W), (P.U.mul Q.V).add (P.V.mul Q.X),
   (P.W.mul Q.U).add (P.X.mul Q.W), (P.W.mul Q.V).add (P.X.mul Q.X)⟩
def Mat4.sub (P Q : Mat4) : Mat4 := ⟨P.U.sub Q.U,P.V.sub Q.V,P.W.sub Q.W,P.X.sub Q.X⟩
def Mat4.scale (P : Mat4) (r : Rat) : Mat4 := ⟨P.U.scale r,P.V.scale r,P.W.scale r,P.X.scale r⟩
def Mat4.act (P : Mat4) (z : Vec × Vec) : Vec × Vec :=
  ((P.U.act z.1).add (P.V.act z.2), (P.W.act z.1).add (P.X.act z.2))

/-! ## Plant, observer, and change of state coordinates -/

def plant (A : Mat) (B x : Vec) (u : Rat) := (A.act x).add (B.scale u)
def observer (A : Mat) (B C L xhat : Vec) (u y : Rat) :=
  (plant A B xhat u).add (L.scale (y-C.dot xhat))
def step (A : Mat) (B C K L : Vec) (z : Vec × Vec) :=
  let u := -(K.dot z.2)
  (plant A B z.1 u,observer A B C L z.2 u (C.dot z.1))
def error (z : Vec × Vec) := z.1.sub z.2

/-- The error dynamics hold for every shared input, even before closing the loop. -/
theorem error_dynamics (A : Mat) (B C L x xhat : Vec) (u : Rat) :
    (plant A B x u).sub (observer A B C L xhat u (C.dot x)) =
      (A.sub (outer L C)).act (x.sub xhat) := by
  simp only [plant, observer, Vec.add, Vec.sub, Vec.scale, Vec.dot,
    Mat.act, Mat.sub, outer, Vec.mk.injEq]
  grind only

theorem closed_error (A : Mat) (B C K L : Vec) (z : Vec × Vec) :
    error (step A B C K L z) = (A.sub (outer L C)).act (error z) :=
  error_dynamics A B C L z.1 z.2 _

/-- U = BK and V = LC may be arbitrary 2 × 2 products. -/
def closed (A U V : Mat) : Mat4 :=
  ⟨A,U.scale (-1),V,(A.sub U).sub V⟩
def triangular (A U V : Mat) : Mat4 :=
  ⟨A.sub U,U,nullMat,A.sub V⟩
def T : Mat4 := ⟨eye,nullMat,eye,eye.scale (-1)⟩
def Tinv : Mat4 := T

theorem closed_step (A : Mat) (B C K L : Vec) (z : Vec × Vec) :
    step A B C K L z = (closed A (outer B K) (outer L C)).act z := by
  simp only [step, plant, observer, Mat4.act, closed, outer, Mat.sub, Mat.scale,
    Mat.act, Vec.add, Vec.scale, Vec.dot, Prod.mk.injEq, Vec.mk.injEq]
  grind only

theorem coordinates (z : Vec × Vec) : T.act z = (z.1, error z) := by
  simp only [T, eye, nullMat, Mat4.act, Mat.act, Mat.scale, Vec.add, Vec.sub, error,
    Prod.mk.injEq, Vec.mk.injEq]
  cases z with
  | mk x y => cases x; simp only [Vec.mk.injEq]; grind only

theorem inverse_change : Tinv.mul T = id4 ∧ T.mul Tinv = id4 := by decide +kernel

theorem separation (A U V : Mat) : (Tinv.mul (closed A U V)).mul T = triangular A U V := by
  cases U
  simp only [Tinv, T, eye, nullMat, closed, triangular, Mat4.mul, Mat.mul, Mat.add, Mat.sub,
    Mat.scale, Mat4.mk.injEq, Mat.mk.injEq]
  grind only

theorem observer_separation (A : Mat) (B C K L : Vec) :
    (Tinv.mul (closed A (outer B K) (outer L C))).mul T =
      ⟨A.sub (outer B K),outer B K,nullMat,A.sub (outer L C)⟩ :=
  separation A _ _

/-! ## Arbitrary finite input and output dimensions

B and L are indexed by columns, K and C by rows. The two contractions
below implement a matrix-vector product and a rectangular matrix product.
-/

section Channels

variable {m p : Nat}

def inject : {n : Nat} → (Fin n → Vec) → (Fin n → Rat) → Vec
  | 0, _, _ => origin
  | n+1, B, u => ((B 0).scale (u 0)).add
      (inject (n := n) (fun i => B i.succ) (fun i => u i.succ))

def channels : {n : Nat} → (Fin n → Vec) → (Fin n → Vec) → Mat
  | 0, _, _ => nullMat
  | n+1, B, K => (outer (B 0) (K 0)).add
      (channels (n := n) (fun i => B i.succ) (fun i => K i.succ))

def measure (C : Fin p → Vec) (x : Vec) := fun i => (C i).dot x

theorem channels_act (B K : Fin m → Vec) (x : Vec) :
    inject B (measure K x) = (channels B K).act x := by
  induction m with
  | zero =>
    simp only [inject, channels, nullMat, origin, Mat.act, Vec.mk.injEq]
    grind only
  | succ m ih =>
    have h := ih (fun i => B i.succ) (fun i => K i.succ)
    unfold measure at h ⊢
    rw [inject, channels, h]
    simp only [outer, Mat.add, Mat.act, Vec.add, Vec.scale, Vec.dot, Vec.mk.injEq]
    grind only

def plantM (A : Mat) (B : Fin m → Vec) (x : Vec) (u : Fin m → Rat) :=
  (A.act x).add (inject B u)

def observerM (A : Mat) (B : Fin m → Vec) (C L : Fin p → Vec)
    (xhat : Vec) (u : Fin m → Rat) (y : Fin p → Rat) :=
  (plantM A B xhat u).add (inject L (fun i => y i - measure C xhat i))

def stepM (A : Mat) (B K : Fin m → Vec) (C L : Fin p → Vec) (z : Vec × Vec) :=
  let u := fun i => -measure K z.2 i
  (plantM A B z.1 u, observerM A B C L z.2 u (measure C z.1))

private theorem innovation (C L : Fin p → Vec) (x z : Vec) :
    inject L (fun i => measure C x i - measure C z i) =
    (channels L C).act (x.sub z) := by
  rw [← channels_act]
  apply congrArg (inject L)
  funext i
  simp only [measure, Vec.dot, Vec.sub]
  grind only

theorem error_dynamics_mimo (A : Mat) (B : Fin m → Vec) (C L : Fin p → Vec)
    (x xhat : Vec) (u : Fin m → Rat) :
    (plantM A B x u).sub (observerM A B C L xhat u (measure C x)) =
      (A.sub (channels L C)).act (x.sub xhat) := by
  rw [observerM, innovation]
  simp only [plantM, Mat.sub, Mat.act, Vec.sub, Vec.add, Vec.mk.injEq]
  grind only

theorem closed_step_mimo (A : Mat) (B K : Fin m → Vec) (C L : Fin p → Vec) (z : Vec × Vec) :
    stepM A B K C L z = (closed A (channels B K) (channels L C)).act z := by
  have hu : (fun i => -measure K z.2 i) = measure K (z.2.scale (-1)) := by
    funext i
    simp only [measure, Vec.dot, Vec.scale]
    grind only
  unfold stepM observerM plantM
  dsimp only
  rw [hu, channels_act, innovation]
  simp only [closed, Mat4.act, Mat.sub, Mat.scale, Mat.act, Vec.add, Vec.sub,
    Vec.scale, Prod.mk.injEq, Vec.mk.injEq]
  grind only

end Channels

/-! ## Characteristic polynomials -/

def det3 (a b c d e f g h i : Rat) := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

/-- Laplace expansion along row one. -/
def Mat4.det (M : Mat4) :=
  let A := M.U
  let B := M.V
  let C := M.W
  let D := M.X
  A.a * det3 A.d B.c B.d C.b D.a D.b C.d D.c D.d -
  A.b * det3 A.c B.c B.d C.a D.a D.b C.c D.c D.d +
  B.a * det3 A.c A.d B.d C.a C.b D.b C.c C.d D.d -
  B.b * det3 A.c A.d B.c C.a C.b D.a C.c C.d D.c

structure Monic4 where
  c₃ : Rat
  c₂ : Rat
  c₁ : Rat
  c₀ : Rat
  deriving DecidableEq, Repr

def Monic4.eval (p : Monic4) (z : Rat) := z^4 + p.c₃*z^3 + p.c₂*z^2 + p.c₁*z + p.c₀

/-- Alternating sums of the principal minors. -/
def Mat4.char (M : Mat4) : Monic4 :=
  let A := M.U
  let B := M.V
  let C := M.W
  let D := M.X
  ⟨-(A.tr+D.tr),
   A.det+D.det+A.tr*D.tr-B.a*C.a-B.b*C.c-B.c*C.b-B.d*C.d,
   -(det3 A.d B.c B.d C.b D.a D.b C.d D.c D.d +
     det3 A.a B.a B.b C.a D.a D.b C.c D.c D.d +
     det3 A.a A.b B.b A.c A.d B.d C.c C.d D.d +
     det3 A.a A.b B.a A.c A.d B.c C.a C.b D.a),
   M.det⟩

def quadProduct (t d u e : Rat) : Monic4 :=
  ⟨-(t+u),d+e+t*u,-(t*e+u*d),d*e⟩

theorem char2 (A : Mat) (z : Rat) :
    ((eye.scale z).sub A).det = z^2 - A.tr*z + A.det := by
  simp only [eye, Mat.det, Mat.scale, Mat.tr, Mat.sub]
  grind only

theorem char4 (M : Mat4) (z : Rat) :
    ((id4.scale z).sub M).det = M.char.eval z := by
  simp only [id4, eye, nullMat, Mat4.scale, Mat4.sub, Mat.sub, Mat.scale, Mat4.char, Mat4.det,
    Mat.det, Mat.tr, det3, Monic4.eval]
  grind only

theorem separation_polynomial (A U V : Mat) :
    (closed A U V).char =
      quadProduct (A.sub U).tr (A.sub U).det (A.sub V).tr (A.sub V).det := by
  simp only [closed, Mat4.char, Mat4.det, Mat.det, Mat.tr, Mat.sub, Mat.scale, det3,
    quadProduct, Monic4.mk.injEq]
  grind only

theorem characteristic_factorization (A U V : Mat) (z : Rat) :
    ((id4.scale z).sub (closed A U V)).det =
      ((eye.scale z).sub (A.sub U)).det * ((eye.scale z).sub (A.sub V)).det := by
  rw [char4, separation_polynomial, char2, char2]
  simp only [quadProduct, Monic4.eval]
  grind only


/-! ## Schur stability

The root test uses pairs x + i y over every linearly ordered commutative
ring with a rational embedding. In particular it is not a test restricted
to roots with rational coordinates. The two polynomial evaluations below
are the real and imaginary parts at such a pair.
-/

/-- Strict quadratic Jury conditions in trace and determinant coordinates. -/
def Jury (A : Mat) : Prop :=
  -1 < A.det ∧ A.det < 1 ∧ -(1 + A.det) < A.tr ∧ A.tr < 1 + A.det

section Spectral

open Std Lean.Grind Lean.Grind.OrderedRing

structure RatEmbedding (R : Type) [CommRing R] [LT R] where
  f : Rat → R
  one : f 1 = 1
  add : ∀ a b, f (a+b) = f a + f b
  neg : ∀ a, f (-a) = -f a
  mul : ∀ a b, f (a*b) = f a * f b
  lt : ∀ {a b}, a < b → f a < f b

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def Root2 (t d x y : R) : Prop :=
  x^2-y^2-t*x+d = 0 ∧ 2*x*y-t*y = 0

def Root4 (p : Monic4) (ι : RatEmbedding R) (x y : R) : Prop :=
  x^4-6*x^2*y^2+y^4 + ι.f p.c₃*(x^3-3*x*y^2) +
    ι.f p.c₂*(x^2-y^2) + ι.f p.c₁*x + ι.f p.c₀ = 0 ∧
  4*x^3*y-4*x*y^3 + ι.f p.c₃*(3*x^2*y-y^3) +
    ι.f p.c₂*(2*x*y) + ι.f p.c₁*y = 0

def SchurStable (M : Mat4) : Prop :=
  ∀ {S : Type} [CommRing S] [LE S] [LT S] [LawfulOrderLT S] [IsLinearOrder S] [OrderedRing S]
    (ι : RatEmbedding S) (x y : S), Root4 M.char ι x y → x^2 + y^2 < 1

private theorem cancel_zero {a b : R} (ha : a ≠ 0) (h : a*b = 0) : b = 0 := by
  by_cases hb : b = 0
  · exact hb
  · have := mul_pos (sq_pos ha) (sq_pos hb)
    rw [show a^2*b^2 = (a*b)^2 by grind only, h] at this
    grind only

private theorem complex_zero {a b c d : R} (hr : a*c-b*d = 0) (hi : a*d+b*c = 0) :
    (a = 0 ∧ b = 0) ∨ (c = 0 ∧ d = 0) := by
  by_cases hab : a = 0 ∧ b = 0
  · exact .inl hab
  have h : a^2 + b^2 ≠ 0 := by
    by_cases ha : a = 0
    · have := sq_pos (a := b) (by grind only)
      grind only
    · have := sq_pos ha
      have := sq_nonneg (a := b)
      grind only
  right
  constructor
  · apply cancel_zero h
    rw [show (a^2+b^2)*c = a*(a*c-b*d)+b*(a*d+b*c) by grind only, hr, hi]
    grind only
  · apply cancel_zero h
    rw [show (a^2+b^2)*d = a*(a*d+b*c)-b*(a*c-b*d) by grind only, hr, hi]
    grind only

private theorem root_split (ι : RatEmbedding R) (t d u e : Rat) (x y : R)
    (h : Root4 (quadProduct t d u e) ι x y) :
    Root2 (ι.f t) (ι.f d) x y ∨ Root2 (ι.f u) (ι.f e) x y := by
  simp only [Root4, quadProduct, ι.neg, ι.add, ι.mul] at h
  unfold Root2
  apply complex_zero <;> grind only

private theorem disk {t d x y : R} (hd : d < 1) (hl : -(1+d) < t) (hu : t < 1+d)
    (h : Root2 t d x y) : x^2+y^2 < 1 := by
  obtain ⟨hr,hi⟩ := h
  by_cases hy : y = 0
  · subst y
    have hx : x < 1 := by
      by_cases h' : x < 1
      · exact h'
      have := mul_nonneg (show 0 ≤ x-1 by grind only) (show 0 ≤ x+1-t by grind only)
      grind only
    have hx' : -1 < x := by
      by_cases h' : -1 < x
      · exact h'
      have := mul_nonneg (show 0 ≤ -x-1 by grind only) (show 0 ≤ -x+1+t by grind only)
      grind only
    have := mul_pos (show 0 < 1-x by grind only) (show 0 < 1+x by grind only)
    grind only
  · have ht := cancel_zero (b := 2*x-t) hy (by grind only)
    have hm := congrArg (· * x) ht
    grind only

theorem jury_disk {A : Mat} (h : Jury A) (ι : RatEmbedding R) (x y : R)
    (hr : Root2 (ι.f A.tr) (ι.f A.det) x y) : x^2+y^2 < 1 := by
  obtain ⟨_,hd,hl,hu⟩ := h
  apply disk _ _ _ hr
  · simpa only [ι.one] using ι.lt hd
  · simpa only [ι.neg, ι.add, ι.one] using ι.lt hl
  · simpa only [ι.add, ι.one] using ι.lt hu

theorem closed_schur {A U V : Mat} (hc : Jury (A.sub U)) (ho : Jury (A.sub V)) :
    SchurStable (closed A U V) := by
  intro S _ _ _ _ _ _ ι x y hr
  rw [separation_polynomial] at hr
  rcases root_split ι _ _ _ _ x y hr with h | h
  · exact jury_disk hc ι x y h
  · exact jury_disk ho ι x y h

theorem observer_schur {A : Mat} {B C K L : Vec}
    (hc : Jury (A.sub (outer B K))) (ho : Jury (A.sub (outer L C))) :
    SchurStable (closed A (outer B K) (outer L C)) :=
  closed_schur hc ho

theorem observer_schur_mimo {m p : Nat} {A : Mat} {B K : Fin m → Vec} {C L : Fin p → Vec}
    (hc : Jury (A.sub (channels B K))) (ho : Jury (A.sub (channels L C))) :
    SchurStable (closed A (channels B K) (channels L C)) :=
  closed_schur hc ho

end Spectral


/-! ## Direct Stein theorem -/

variable {A P Q : Mat}

/-- Equivalent sign convention for Aᵀ P A − P = −Q. -/
def Stein (A P Q : Mat) : Prop := P.sub (P.pull A) = Q

theorem stein_iff (A P Q : Mat) :
    Stein A P Q ↔ (P.pull A).sub P = Q.scale (-1) := by
  cases Q
  simp only [Stein, Mat.sub, Mat.scale, Mat.mk.injEq]
  grind only

private theorem quad_nonneg (hp : P.PD) (x : Vec) : 0 ≤ P.quad x := by
  by_cases hx : x = origin
  · simp only [hx, Mat.quad, Vec.dot, origin]; grind only
  · exact Rat.le_of_lt (hp.2 x hx)

private theorem quad_pull (P A : Mat) (x : Vec) :
    (P.pull A).quad x = P.quad (A.act x) := by
  simp only [Mat.pull, Mat.transpose, Mat.mul, Mat.quad, Vec.dot, Mat.act]
  grind only

private theorem quad_scale (P : Mat) (c : Rat) (x : Vec) :
    (P.scale c).quad x = c * P.quad x := by
  simp only [Mat.scale, Mat.quad, Vec.dot, Mat.act]
  grind only

private theorem quad_sub (P Q : Mat) (x : Vec) :
    (P.sub Q).quad x = P.quad x - Q.quad x := by
  simp only [Mat.sub, Mat.quad, Vec.dot, Mat.act]
  grind only

private theorem quad_add (P Q : Mat) (x : Vec) :
    (P.add Q).quad x = P.quad x + Q.quad x := by
  simp only [Mat.add, Mat.quad, Vec.dot, Mat.act]
  grind only

theorem stein_decrement (h : Stein A P Q) (x : Vec) :
    P.quad x - P.quad (A.act x) = Q.quad x := by
  rw [← quad_pull, ← quad_sub, show P.sub (P.pull A) = Q from h]

theorem lyapunov_strict (hq : Q.PD) (h : Stein A P Q) (x : Vec) (hx : x ≠ origin) :
    P.quad (A.act x) < P.quad x := by
  have := stein_decrement h x
  have := hq.2 x hx
  grind only

private theorem pd_invariants (hp : P.PD) : 0 < P.tr ∧ 0 < P.det := by
  have ha : 0 < P.a := by
    have h := hp.2 ⟨1,0⟩ (by decide)
    simp only [Mat.quad, Vec.dot, Mat.act] at h
    grind only
  have hd : 0 < P.d := by
    have h := hp.2 ⟨0,1⟩ (by decide)
    simp only [Mat.quad, Vec.dot, Mat.act] at h
    grind only
  have ht : 0 < P.a * P.det := by
    have h := hp.2 ⟨-P.b,P.a⟩ (by simp only [origin]; grind only)
    simp only [Mat.quad, Vec.dot, Mat.act, Mat.det] at h ⊢
    grind only
  constructor
  · unfold Mat.tr; grind only
  · rcases Lean.Grind.OrderedRing.mul_pos_iff.mp ht with h | h <;> grind only

/-- Two bounds obtained using a quarter turn and the Cayley–Hamilton identity. -/
theorem energy_bounds (hp : P.PD) (x : Vec) :
    P.quad x ≤ P.tr * x.normSq ∧ P.det * x.normSq ≤ P.tr * P.quad x := by
  constructor
  · have h := quad_nonneg hp ⟨-x.y,x.x⟩
    simp only [Mat.quad, Vec.dot, Mat.act, Vec.normSq, Mat.tr] at h ⊢
    grind only
  · have eq : P.tr * P.quad x - P.det * x.normSq = (P.act x).normSq := by
      have hs := hp.1
      unfold Mat.Sym at hs
      simp only [Mat.quad, Vec.dot, Mat.act, Vec.normSq, Mat.tr, Mat.det, hs]
      grind only
    have := Lean.Grind.OrderedRing.sq_nonneg (a := (P.act x).x)
    have := Lean.Grind.OrderedRing.sq_nonneg (a := (P.act x).y)
    unfold Vec.normSq at eq ⊢
    grind only

/-- A rational uniform contraction factor, with no square roots. -/
def decayRatio (P Q : Mat) := P.tr * Q.tr / (P.tr * Q.tr + Q.det)

theorem decay_bounds (hp : P.PD) (hq : Q.PD) :
    0 ≤ decayRatio P Q ∧ decayRatio P Q < 1 := by
  have ht := Rat.mul_pos (pd_invariants hp).1 (pd_invariants hq).1
  have hd := (pd_invariants hq).2
  have hb : 0 < P.tr * Q.tr + Q.det := by grind only
  unfold decayRatio
  constructor
  · rw [Rat.div_def]
    exact Rat.le_of_lt (Rat.mul_pos ht (Rat.inv_pos.mpr hb))
  · rw [Rat.div_lt_iff hb]; grind only

private theorem ratio_ineq {u v p q : Rat} (hu : 0 < u) (hv : 0 < v) (hq : 0 ≤ q)
    (h : v * p ≤ u * q) : p - q ≤ u / (u+v) * p := by
  have ht : 0 < u+v := by grind only
  have := Rat.mul_nonneg (Rat.le_of_lt hv) hq
  apply Rat.le_of_mul_le_mul_right _ ht
  rw [show u / (u+v) * p * (u+v) = u / (u+v) * (u+v) * p by grind only,
      Rat.div_mul_cancel (Rat.ne_of_gt ht)]
  grind only

theorem lyapunov_decay (hp : P.PD) (hq : Q.PD) (h : Stein A P Q) (x : Vec) :
    P.quad (A.act x) ≤ decayRatio P Q * P.quad x := by
  have ht := (pd_invariants hp).1
  obtain ⟨hs, hd⟩ := pd_invariants hq
  have h₁ := Rat.mul_le_mul_of_nonneg_left (energy_bounds hp x).1 (Rat.le_of_lt hd)
  have h₂ := Rat.mul_le_mul_of_nonneg_left (energy_bounds hq x).2 (Rat.le_of_lt ht)
  rw [show P.quad (A.act x) = P.quad x - Q.quad x by
        have := stein_decrement h x; grind only]
  exact ratio_ineq (Rat.mul_pos ht hs) hd (quad_nonneg hq x) (by grind only)

/-- The same factor applies at every step of every trajectory. -/
theorem trajectory_decay (hp : P.PD) (hq : Q.PD) (h : Stein A P Q)
    (x : Nat → Vec) (e : ∀ n, x (n+1) = A.act (x n)) (n : Nat) :
    P.quad (x n) ≤ (decayRatio P Q)^n * P.quad (x 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [e, Rat.pow_succ]
    apply Rat.le_trans (lyapunov_decay hp hq h (x n))
    have := Rat.mul_le_mul_of_nonneg_left ih (decay_bounds hp hq).1
    grind only

/-- The contraction is uniform in x, including x = 0. -/
theorem direct_lyapunov (hp : P.PD) (hq : Q.PD) (h : Stein A P Q) :
    ∃ ρ : Rat, 0 ≤ ρ ∧ ρ < 1 ∧
      (∀ x, P.quad (A.act x) ≤ ρ * P.quad x) ∧
      (∀ x, x ≠ origin → P.quad (A.act x) < P.quad x) :=
  ⟨decayRatio P Q, (decay_bounds hp hq).1, (decay_bounds hp hq).2,
   lyapunov_decay hp hq h, lyapunov_strict hq h⟩

/-! ## Constructive converse and uniqueness

Write t = tr A, d = det A, h = 1 + d and Δ = h² − t². Set H = hA − dtI.
Cayley–Hamilton gives HA = AH = tA − dhI. Consequently, subtracting
the two pullbacks of Q by H and HA cancels the mixed terms, leaving
Δ (Aᵀ Q A − d² Q). This gives a two-sided inverse of the Stein operator
and a positive decomposition of its numerator.
-/

def gap (A : Mat) := (1+A.det)^2-A.tr^2
def denominator (A : Mat) := (1-A.det^2)*gap A
def transform (A : Mat) := (A.scale (1+A.det)).sub (eye.scale (A.det*A.tr))
def numerator (A Q : Mat) := (Q.pull (transform A)).add (Q.scale (gap A))
def steinSolution (A Q : Mat) := (numerator A Q).scale (denominator A)⁻¹

theorem gap_pos (ha : Jury A) : 0 < gap A := by
  obtain ⟨_,_,hl,hu⟩ := ha
  have := Rat.mul_pos (show 0 < 1+A.det-A.tr by grind only)
    (show 0 < 1+A.det+A.tr by grind only)
  unfold gap
  grind only

theorem denominator_pos (ha : Jury A) : 0 < denominator A := by
  apply Rat.mul_pos _ (gap_pos ha)
  obtain ⟨hl,hu,_⟩ := ha
  have := Rat.mul_pos (show 0 < 1-A.det by grind only) (show 0 < 1+A.det by grind only)
  grind only

private theorem pull_add (P Q A : Mat) :
    (P.add Q).pull A = (P.pull A).add (Q.pull A) := by
  simp only [Mat.pull, Mat.transpose, Mat.mul, Mat.add, Mat.mk.injEq]
  grind only

private theorem pull_sub (P Q A : Mat) :
    (P.sub Q).pull A = (P.pull A).sub (Q.pull A) := by
  simp only [Mat.pull, Mat.transpose, Mat.mul, Mat.sub, Mat.mk.injEq]
  grind only

private theorem pull_scale (P A : Mat) (c : Rat) :
    (P.scale c).pull A = (P.pull A).scale c := by
  simp only [Mat.pull, Mat.transpose, Mat.mul, Mat.scale, Mat.mk.injEq]
  grind only

private theorem pull_mul (P A B : Mat) : (P.pull A).pull B = P.pull (A.mul B) := by
  simp only [Mat.pull, Mat.transpose, Mat.mul, Mat.mk.injEq]
  grind only

private theorem transform_mul (A : Mat) :
    (transform A).mul A = (A.scale A.tr).sub (eye.scale (A.det*(1+A.det))) := by
  simp only [transform, Mat.mul, Mat.scale, Mat.tr, Mat.det, eye, Mat.sub, Mat.mk.injEq]
  grind only

private theorem transform_comm (A : Mat) : A.mul (transform A) = (transform A).mul A := by
  simp only [transform, Mat.mul, Mat.scale, eye, Mat.sub, Mat.mk.injEq]
  grind only

private theorem pull_difference (A Q : Mat) (h t d : Rat) :
    (Q.pull ((A.scale h).sub (eye.scale (d*t)))).sub
      (Q.pull ((A.scale t).sub (eye.scale (d*h)))) =
    ((Q.pull A).sub (Q.scale (d^2))).scale (h^2-t^2) := by
  simp only [Mat.pull, Mat.transpose, Mat.mul, Mat.scale, eye, Mat.sub, Mat.mk.injEq]
  grind only

private theorem combine (P Q R S : Mat) (d g : Rat)
    (h : P.sub Q = (R.sub (S.scale (d^2))).scale g) :
    (P.add (S.scale g)).sub (Q.add (R.scale g)) = S.scale ((1-d^2)*g) := by
  simp only [Mat.sub, Mat.add, Mat.scale, Mat.mk.injEq] at h ⊢
  grind only

/-- Matrix identity valid even for nonsymmetric Q and non-Schur A. -/
theorem numerator_difference (A Q : Mat) :
    (numerator A Q).sub ((numerator A Q).pull A) = Q.scale (denominator A) := by
  unfold numerator denominator
  rw [pull_add, pull_scale, pull_mul, transform_mul]
  exact combine _ _ _ _ _ _ (pull_difference A Q (1+A.det) A.tr A.det)

/-- The same numerator is a left inverse up to the scalar denominator. -/
theorem numerator_stein (A P : Mat) :
    numerator A (P.sub (P.pull A)) = P.scale (denominator A) := by
  rw [← numerator_difference]
  unfold numerator
  rw [pull_add, pull_scale, pull_sub, pull_mul, pull_mul, transform_comm]
  simp only [Mat.sub, Mat.add, Mat.scale, Mat.mk.injEq]
  grind only

private theorem scale_cancel (P : Mat) {c : Rat} (hc : 0 < c) : (P.scale c).scale c⁻¹ = P := by
  cases P
  simp only [Mat.scale, ← Rat.mul_assoc, Rat.inv_mul_cancel c (Rat.ne_of_gt hc),
    Rat.one_mul]

private theorem scale_sub (P Q : Mat) (c : Rat) :
    (P.scale c).sub (Q.scale c) = (P.sub Q).scale c := by
  simp only [Mat.scale, Mat.sub, Mat.mk.injEq]
  grind only

theorem stein_solved (ha : Jury A) (Q : Mat) : Stein A (steinSolution A Q) Q := by
  unfold Stein steinSolution
  rw [pull_scale, scale_sub, numerator_difference, scale_cancel _ (denominator_pos ha)]

theorem stein_unique (ha : Jury A) (h : Stein A P Q) : P = steinSolution A Q := by
  unfold steinSolution
  rw [← show P.sub (P.pull A) = Q from h, numerator_stein, scale_cancel _ (denominator_pos ha)]

private theorem pull_sym (hs : Q.Sym) (M : Mat) : (Q.pull M).Sym := by
  unfold Mat.Sym at *
  simp only [Mat.pull, Mat.transpose, Mat.mul, hs]
  grind only

theorem stein_symmetric (A : Mat) (hs : Q.Sym) : (steinSolution A Q).Sym := by
  have ht := pull_sym hs (transform A)
  unfold Mat.Sym at *
  simp only [steinSolution, numerator, Mat.add, Mat.scale, ht, hs]

theorem stein_positive (ha : Jury A) (hq : Q.PD) : (steinSolution A Q).PD := by
  refine ⟨stein_symmetric A hq.1, ?_⟩
  intro x hx
  unfold steinSolution numerator
  rw [quad_scale, quad_add, quad_pull, quad_scale]
  apply Rat.mul_pos (Rat.inv_pos.mpr (denominator_pos ha))
  have := quad_nonneg hq ((transform A).act x)
  have := Rat.mul_pos (gap_pos ha) (hq.2 x hx)
  grind only

/-- A symmetric positive definite solution with uniqueness among all matrices. -/
theorem converse_stein (ha : Jury A) (hq : Q.PD) :
    ∃ P, P.PD ∧ Stein A P Q ∧ ∀ R, Stein A R Q → R = P :=
  ⟨steinSolution A Q, stein_positive ha hq, stein_solved ha Q, fun _ h => stein_unique ha h⟩

#print axioms error_dynamics
#print axioms closed_error
#print axioms closed_step
#print axioms coordinates
#print axioms inverse_change
#print axioms separation
#print axioms observer_separation
#print axioms channels_act
#print axioms error_dynamics_mimo
#print axioms closed_step_mimo
#print axioms char2
#print axioms char4
#print axioms separation_polynomial
#print axioms characteristic_factorization
#print axioms jury_disk
#print axioms closed_schur
#print axioms observer_schur
#print axioms observer_schur_mimo
#print axioms stein_iff
#print axioms stein_decrement
#print axioms lyapunov_strict
#print axioms energy_bounds
#print axioms decay_bounds
#print axioms lyapunov_decay
#print axioms trajectory_decay
#print axioms direct_lyapunov
#print axioms gap_pos
#print axioms denominator_pos
#print axioms numerator_difference
#print axioms numerator_stein
#print axioms stein_solved
#print axioms stein_unique
#print axioms stein_symmetric
#print axioms stein_positive
#print axioms converse_stein

end ObserverSeparationControl
