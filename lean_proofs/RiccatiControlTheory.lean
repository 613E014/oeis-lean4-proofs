import Std

/-!
# Discrete-time Riccati control and pole assignment in dimension two

All entries are rational. A row and a column are both stored as two
coordinates. The feedback convention throughout is u = K x, hence
the closed loop is A + B K. The LQR and Ackermann gains include the
minus sign appropriate to this convention.
-/
namespace RiccatiControl

structure Vec where
  x : Rat
  y : Rat
  deriving DecidableEq, Repr

structure Mat where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  deriving DecidableEq, Repr

def zero : Vec := ⟨0,0⟩
def Vec.dot (x y : Vec) := x.x*y.x + x.y*y.y
def Vec.add (x y : Vec) : Vec := ⟨x.x+y.x,x.y+y.y⟩
def Vec.scale (x : Vec) (r : Rat) : Vec := ⟨r*x.x,r*x.y⟩
def outer (x y : Vec) : Mat := ⟨x.x*y.x,x.x*y.y,x.y*y.x,x.y*y.y⟩
def eye : Mat := ⟨1,0,0,1⟩

namespace Mat
def add (A B : Mat) : Mat := ⟨A.a+B.a,A.b+B.b,A.c+B.c,A.d+B.d⟩
def sub (A B : Mat) : Mat := ⟨A.a-B.a,A.b-B.b,A.c-B.c,A.d-B.d⟩
def scale (A : Mat) (r : Rat) : Mat := ⟨r*A.a,r*A.b,r*A.c,r*A.d⟩
def transpose (A : Mat) : Mat := ⟨A.a,A.c,A.b,A.d⟩
def mul (A B : Mat) : Mat :=
  ⟨A.a*B.a+A.b*B.c,A.a*B.b+A.b*B.d,A.c*B.a+A.d*B.c,A.c*B.b+A.d*B.d⟩
def act (A : Mat) (x : Vec) : Vec := ⟨A.a*x.x+A.b*x.y,A.c*x.x+A.d*x.y⟩
def row (A : Mat) (k : Vec) : Vec := A.transpose.act k
def tr (A : Mat) := A.a + A.d
def det (A : Mat) := A.a*A.d - A.b*A.c
def quad (A : Mat) (x : Vec) := x.dot (A.act x)
def pull (P A : Mat) := (A.transpose.mul P).mul A
def Sym (P : Mat) : Prop := P.b = P.c
def PD (P : Mat) : Prop := P.Sym ∧ ∀ x, x ≠ zero → 0 < P.quad x
end Mat

def step (A : Mat) (B x : Vec) (u : Rat) := (A.act x).add (B.scale u)
def closed (A : Mat) (B K : Vec) := A.add (outer B K)
variable {A P Q : Mat} {B : Vec} {R : Rat}

theorem feedback_step (A : Mat) (B K x : Vec) :
    step A B x (K.dot x) = (closed A B K).act x := by
  simp only [step, Vec.add, Vec.scale, closed, Mat.act, Mat.add, outer, Vec.dot, Vec.mk.injEq]
  grind only

theorem quad_nonneg (hp : P.PD) (x : Vec) : 0 ≤ P.quad x := by
  by_cases hx : x = zero
  · simp [hx, Mat.quad, Mat.act, Vec.dot, zero, Rat.zero_add]
  · exact Rat.le_of_lt (hp.2 x hx)

theorem pull_quad (P A : Mat) (x : Vec) :
    (P.pull A).quad x = P.quad (A.act x) := by
  simp only [Mat.pull, Mat.transpose, Mat.mul, Mat.quad, Vec.dot, Mat.act]
  grind only

private theorem pull_sym (hp : P.Sym) (A : Mat) : (P.pull A).Sym := by
  unfold Mat.Sym at *
  simp only [Mat.pull, Mat.mul, Mat.transpose, hp]
  grind only

private theorem quad_ext (hp : P.Sym) (hq : Q.Sym)
    (h : ∀ x, P.quad x = Q.quad x) : P = Q := by
  have hx := h ⟨1,0⟩
  have hy := h ⟨0,1⟩
  have hs := h ⟨1,1⟩
  cases P
  cases Q
  simp only [Mat.Sym, Mat.quad, Mat.act, Vec.dot, Mat.mk.injEq] at hp hq hx hy hs ⊢
  grind only

/-! ## The discrete algebraic Riccati equation -/

def weight (P : Mat) (B : Vec) (R : Rat) := R + P.quad B
def cross (A P : Mat) (B : Vec) := A.row (P.row B)
def gain (A P : Mat) (B : Vec) (R : Rat) := (cross A P B).scale (-(weight P B R)⁻¹)

/-- The rightmost outer product is (Aᵀ P B)(Bᵀ P A). -/
def DARE (A P Q : Mat) (B : Vec) (R : Rat) : Prop :=
  P = (Q.add (P.pull A)).sub
    ((outer (A.transpose.act (P.act B)) (cross A P B)).scale (weight P B R)⁻¹)

structure Solution (A P Q : Mat) (B : Vec) (R : Rat) : Prop where
  state : Q.PD
  input : 0 < R
  terminal : P.PD
  riccati : DARE A P Q B R

theorem weight_pos (h : Solution A P Q B R) : 0 < weight P B R := by
  have := quad_nonneg h.terminal B
  have := h.input
  unfold weight
  grind only

private theorem quad_sub (M N : Mat) (x : Vec) :
    (M.sub N).quad x = M.quad x - N.quad x := by
  simp only [Mat.sub, Mat.quad, Mat.act, Vec.dot]; grind only

private theorem quad_add (M N : Mat) (x : Vec) :
    (M.add N).quad x = M.quad x + N.quad x := by
  simp only [Mat.add, Mat.quad, Mat.act, Vec.dot]; grind only

private theorem rank_one (k x : Vec) (r : Rat) :
    ((outer k k).scale r).quad x = r * (k.dot x)^2 := by
  simp only [Mat.scale, Mat.quad, Mat.act, Vec.dot, outer]; grind only

theorem riccati_quad (h : Solution A P Q B R) (x : Vec) :
    P.quad x = Q.quad x + P.quad (A.act x) -
      (weight P B R)⁻¹ * ((cross A P B).dot x)^2 := by
  have t : A.transpose.act (P.act B) = cross A P B := by
    have hs := h.terminal.1
    unfold Mat.Sym at hs
    simp only [cross, Mat.row, Mat.transpose, Mat.act, hs]
  have e := congrArg (fun M => M.quad x) h.riccati
  simpa only [quad_sub, quad_add, pull_quad, t, rank_one] using e

private theorem step_quad (hs : P.Sym) (A : Mat) (B x : Vec) (u : Rat) :
    P.quad (step A B x u) =
      P.quad (A.act x) + 2*u*((cross A P B).dot x) + P.quad B*u^2 := by
  unfold Mat.Sym at hs
  simp only [Mat.quad, step, Vec.dot, Vec.add, Vec.scale, Mat.act, cross, Mat.row, Mat.transpose, hs]
  grind only

private theorem square_identity (w t u : Rat) (hw : 0 < w) :
    2*u*t + w*u^2 = -(w⁻¹*t^2) + w*(u - -w⁻¹*t)^2 := by
  have := Rat.inv_mul_cancel w (Rat.ne_of_gt hw)
  grind only

def stage (Q : Mat) (R : Rat) (x : Vec) (u : Rat) := Q.quad x + R*u^2

theorem bellman_step (h : Solution A P Q B R) (x : Vec) (u : Rat) :
    stage Q R x u + P.quad (step A B x u) =
      P.quad x + weight P B R * (u - (gain A P B R).dot x)^2 := by
  have g : (gain A P B R).dot x = -(weight P B R)⁻¹ * (cross A P B).dot x := by
    simp only [gain, Vec.scale, Vec.dot]; grind only
  rw [stage, step_quad h.terminal.1, riccati_quad h x, g]
  have eq := square_identity _ ((cross A P B).dot x) u (weight_pos h)
  unfold weight at eq ⊢
  grind only


/-! ## Finite horizons

A list is read in chronological order. Each fold advances the state by
the actual first input before evaluating the remainder of the horizon.
-/

def terminalState (A : Mat) (B : Vec) : Vec → List Rat → Vec
  | x, [] => x
  | x, u :: us => terminalState A B (step A B x u) us

def stageSum (A Q : Mat) (B : Vec) (R : Rat) : Vec → List Rat → Rat
  | _, [] => 0
  | x, u :: us => stage Q R x u + stageSum A Q B R (step A B x u) us

def cost (A P Q : Mat) (B : Vec) (R : Rat) (x : Vec) (us : List Rat) :=
  stageSum A Q B R x us + P.quad (terminalState A B x us)

def deviationSum (A : Mat) (B K : Vec) (w : Rat) : Vec → List Rat → Rat
  | _, [] => 0
  | x, u :: us => w*(u-K.dot x)^2 + deviationSum A B K w (step A B x u) us

def feedback (A : Mat) (B K : Vec) : Vec → Nat → List Rat
  | _, 0 => []
  | x, n+1 => K.dot x :: feedback A B K (step A B x (K.dot x)) n

theorem feedback_length (A : Mat) (B K x : Vec) (n : Nat) :
    (feedback A B K x n).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [feedback, List.length_cons, ih]

/-- Bellman's identity, including the terminal penalty and the exact excess cost. -/
theorem finite_horizon (h : Solution A P Q B R) (x : Vec) (us : List Rat) :
    stageSum A Q B R x us + P.quad (terminalState A B x us) =
      P.quad x + deviationSum A B (gain A P B R) (weight P B R) x us := by
  induction us generalizing x with
  | nil => simp [stageSum, terminalState, deviationSum, Rat.zero_add, Rat.add_zero]
  | cons u us ih =>
    rw [stageSum, terminalState, deviationSum, Rat.add_assoc, ih, ← Rat.add_assoc,
        bellman_step h, Rat.add_assoc]

private theorem deviation_nonneg {w : Rat} (hw : 0 < w) (A : Mat) (B K x : Vec) (us : List Rat) :
    0 ≤ deviationSum A B K w x us := by
  induction us generalizing x with
  | nil => exact Rat.le_refl
  | cons u us ih =>
    rw [deviationSum]
    exact Rat.add_nonneg (Rat.mul_nonneg (Rat.le_of_lt hw) Lean.Grind.OrderedRing.sq_nonneg) (ih _)

theorem deviation_zero_iff {w : Rat} (hw : 0 < w) (A : Mat) (B K x : Vec) (us : List Rat) :
    deviationSum A B K w x us = 0 ↔ us = feedback A B K x us.length := by
  induction us generalizing x with
  | nil => simp [feedback, deviationSum]
  | cons u us ih =>
    rw [deviationSum, List.length_cons, feedback, List.cons.injEq]
    constructor
    · intro h
      have hu : u = K.dot x := by
        by_cases he : u = K.dot x
        · exact he
        · have hp := Rat.mul_pos hw
            (Lean.Grind.OrderedRing.sq_pos (a := u-K.dot x) (by grind only))
          have := deviation_nonneg hw A B K (step A B x u) us
          grind only
      subst u
      rw [Rat.sub_self, show (0:Rat)^2 = 0 by decide, Rat.mul_zero, Rat.zero_add] at h
      exact ⟨rfl,(ih _).mp h⟩
    · rintro ⟨rfl,ht⟩
      rw [Rat.sub_self, show (0:Rat)^2 = 0 by decide, Rat.mul_zero, Rat.zero_add]
      exact (ih _).mpr ht

theorem cost_lower_bound (h : Solution A P Q B R) (x : Vec) (us : List Rat) :
    P.quad x ≤ cost A P Q B R x us := by
  rw [cost, finite_horizon h]
  have := deviation_nonneg (weight_pos h) A B (gain A P B R) x us
  grind only

theorem cost_eq_iff (h : Solution A P Q B R) (x : Vec) (us : List Rat) :
    cost A P Q B R x us = P.quad x ↔ us = feedback A B (gain A P B R) x us.length := by
  rw [cost, finite_horizon h, ← deviation_zero_iff (weight_pos h)]
  grind only

theorem feedback_value (h : Solution A P Q B R) (x : Vec) (n : Nat) :
    cost A P Q B R x (feedback A B (gain A P B R) x n) = P.quad x := by
  rw [cost_eq_iff h, feedback_length]

def Optimal (A P Q : Mat) (B : Vec) (R : Rat) (x : Vec) (n : Nat) (us : List Rat) : Prop :=
  us.length = n ∧ ∀ vs, vs.length = n → cost A P Q B R x us ≤ cost A P Q B R x vs

/-- For each horizon and initial state, an input list minimizes the entire
cost over every competing list of the same length iff it is the feedback list. -/
theorem optimal_iff_feedback (h : Solution A P Q B R) (x : Vec) (n : Nat) (us : List Rat) :
    Optimal A P Q B R x n us ↔ us = feedback A B (gain A P B R) x n := by
  constructor
  · rintro ⟨hl,hm⟩
    have u := hm _ (feedback_length A B (gain A P B R) x n)
    rw [feedback_value h] at u
    have eq := (cost_eq_iff h x us).mp (Rat.le_antisymm u (cost_lower_bound h x us))
    rwa [hl] at eq
  · rintro rfl
    refine ⟨feedback_length _ _ _ _ _, fun vs _ => ?_⟩
    rw [feedback_value h]
    exact cost_lower_bound h x vs

theorem unique_optimum (h : Solution A P Q B R) (x : Vec) (n : Nat) :
    ∃ us, Optimal A P Q B R x n us ∧ ∀ vs, Optimal A P Q B R x n vs → vs = us :=
  ⟨_,(optimal_iff_feedback h x n _).mpr rfl,fun vs hv => (optimal_iff_feedback h x n vs).mp hv⟩

/-! ## Closed-loop Lyapunov identity -/

def loss (Q : Mat) (R : Rat) (K : Vec) := Q.add ((outer K K).scale R)

theorem loss_pd (hq : Q.PD) (hr : 0 < R) (K : Vec) : (loss Q R K).PD := by
  constructor
  · have := hq.1
    simp only [Mat.Sym, loss, Mat.add, Mat.scale, outer] at this ⊢
    grind only
  · intro x hx
    rw [loss, quad_add, rank_one]
    have := hq.2 x hx
    have := Rat.mul_nonneg (Rat.le_of_lt hr) (Lean.Grind.OrderedRing.sq_nonneg (a := K.dot x))
    grind only

theorem lyapunov_identity (h : Solution A P Q B R) :
    let K := gain A P B R
    P.sub (P.pull (closed A B K)) = loss Q R K := by
  intro K
  apply quad_ext _ (loss_pd h.state h.input K).1
  · intro x
    rw [quad_sub, pull_quad, loss, quad_add, rank_one]
    have eq := bellman_step h x (K.dot x)
    change stage Q R x (K.dot x) + P.quad (step A B x (K.dot x)) =
      P.quad x + weight P B R * (K.dot x - K.dot x)^2 at eq
    rw [feedback_step, stage, Rat.sub_self, show (0:Rat)^2 = 0 by decide,
        Rat.mul_zero, Rat.add_zero] at eq
    grind only
  · have hp := h.terminal.1
    have hs := pull_sym hp (closed A B K)
    simp only [Mat.Sym, Mat.sub] at hs hp ⊢
    grind only

def StrictLyapunov (P F : Mat) : Prop := P.PD ∧ (P.sub (P.pull F)).PD

theorem closed_loop_lyapunov (h : Solution A P Q B R) :
    StrictLyapunov P (closed A B (gain A P B R)) := by
  refine ⟨h.terminal, ?_⟩
  rw [lyapunov_identity h]
  exact loss_pd h.state h.input _

theorem strict_decrease {F : Mat} (h : StrictLyapunov P F) {x : Vec} (hx : x ≠ zero) :
    P.quad (F.act x) < P.quad x := by
  have e := h.2.2 x hx
  rw [quad_sub, pull_quad] at e
  grind only


/-! ## Schur stability from strict Lyapunov decrease

For the monic characteristic polynomial λ² − tr(F) λ + det(F),
the following are the three strict quadratic Jury inequalities.
-/

def Schur (F : Mat) : Prop :=
  F.det < 1 ∧ 0 < 1-F.tr+F.det ∧ 0 < 1+F.tr+F.det

private theorem pd_minors (hp : P.PD) : 0 < P.a ∧ 0 < P.det := by
  have ha := hp.2 ⟨1,0⟩ (by unfold zero; decide)
  simp only [Mat.quad, Vec.dot, Mat.act, Rat.one_mul, Rat.mul_one, Rat.mul_zero,
    Rat.zero_mul, Rat.add_zero] at ha
  refine ⟨ha,(Rat.mul_pos_iff_of_pos_left ha).mp ?_⟩
  have he : P.a*P.det = P.quad ⟨-P.b,P.a⟩ := by
    have hs := hp.1
    unfold Mat.Sym at hs
    simp only [Mat.det, Mat.quad, Vec.dot, Mat.act, hs]
    grind only
  rw [he]
  apply hp.2
  intro hz
  have hv := congrArg Vec.y hz
  exact Rat.ne_of_gt ha hv

private theorem det_pull (P F : Mat) : (P.pull F).det = P.det*F.det^2 := by
  simp only [Mat.det, Mat.pull, Mat.transpose, Mat.mul]
  grind only

private theorem det_increase {D H : Mat} (hd : D.PD) (hs : H.Sym)
    (hn : ∀ x, 0 ≤ H.quad x) : H.det < (D.add H).det := by
  obtain ⟨ha,hm⟩ := pd_minors hd
  have h₁ : 0 ≤ H.a := by
    have := hn ⟨1,0⟩
    simpa only [Mat.quad, Vec.dot, Mat.act, Rat.one_mul, Rat.mul_one, Rat.mul_zero,
      Rat.zero_mul, Rat.add_zero] using this
  have eq : D.a*((D.add H).det - H.det) =
      D.a*D.det + D.det*H.a + H.quad ⟨-D.b,D.a⟩ := by
    have t := hd.1
    unfold Mat.Sym at t hs
    simp only [Mat.add, Mat.det, Mat.quad, Mat.act, Vec.dot, t, hs]
    grind only
  apply (Rat.lt_iff_sub_pos _ _).mpr
  apply (Rat.mul_pos_iff_of_pos_left ha).mp
  rw [eq]
  have := Rat.mul_pos ha hm
  have := Rat.mul_nonneg (Rat.le_of_lt hm) h₁
  have := hn ⟨-D.b,D.a⟩
  grind only

private theorem det_bounds {F : Mat} (h : StrictLyapunov P F) : -1 < F.det ∧ F.det < 1 := by
  have hl := det_increase h.2 (pull_sym h.1.1 F)
    (fun x => by rw [pull_quad]; exact quad_nonneg h.1 _)
  have eq (M N : Mat) : (M.sub N).add N = M := by
    simp only [Mat.sub, Mat.add, Rat.sub_add_cancel]
  rw [eq, det_pull] at hl
  have hh : F.det^2 < 1 :=
    (Rat.mul_lt_mul_left (pd_minors h.1).2).mp (by rw [Rat.mul_one]; exact hl)
  have h₁ := Lean.Grind.OrderedRing.sq_nonneg (a := F.det+1)
  have h₂ := Lean.Grind.OrderedRing.sq_nonneg (a := F.det-1)
  rw [show (F.det+1)^2 = F.det^2+2*F.det+1 by grind only] at h₁
  rw [show (F.det-1)^2 = F.det^2-2*F.det+1 by grind only] at h₂
  grind only

/-- In two dimensions the product of the two endpoint evaluations
times det P is a positive determinant plus a square. -/
theorem lyapunov_schur {F : Mat} (h : StrictLyapunov P F) : Schur F := by
  let k := (P.mul F).b - (P.mul F).c
  have eq : P.det*((1-F.tr+F.det)*(1+F.tr+F.det)) =
      (P.sub (P.pull F)).det + k^2 := by
    have hs := h.1.1
    unfold Mat.Sym at hs
    simp only [k, Mat.tr, Mat.det, Mat.sub, Mat.pull, Mat.mul, Mat.transpose, hs]
    grind only
  have ht : 0 < (1-F.tr+F.det)*(1+F.tr+F.det) := by
    apply (Rat.mul_pos_iff_of_pos_left (pd_minors h.1).2).mp
    rw [eq]
    have := (pd_minors h.2).2
    have := Lean.Grind.OrderedRing.sq_nonneg (a := k)
    grind only
  have hb := det_bounds h
  rcases Lean.Grind.OrderedRing.mul_pos_iff.mp ht with hpos | hneg
  · exact ⟨hb.2,hpos⟩
  · grind only

theorem closed_loop_schur (h : Solution A P Q B R) : Schur (closed A B (gain A P B R)) :=
  lyapunov_schur (closed_loop_lyapunov h)

/-! ## Kalman controllability and arbitrary pole placement -/

def Mat.adj (A : Mat) : Mat := ⟨A.d,-A.b,-A.c,A.a⟩
def Mat.inv (A : Mat) := A.adj.scale A.det⁻¹
def columns (x y : Vec) : Mat := ⟨x.x,y.x,x.y,y.y⟩
def kalman (A : Mat) (B : Vec) := columns B (A.act B)
def Controllable (A : Mat) (B : Vec) : Prop := (kalman A B).det ≠ 0

def charPoly (A : Mat) (z : Rat) := ((eye.scale z).sub A).det
def Places (A : Mat) (B K : Vec) (p₁ p₀ : Rat) : Prop :=
  ∀ z : Rat, charPoly (closed A B K) z = z^2+p₁*z+p₀

def desired (A : Mat) (p₁ p₀ : Rat) :=
  ((A.mul A).add (A.scale p₁)).add (eye.scale p₀)

/-- −e₂ᵀ [B, AB]⁻¹ (A² + p₁ A + p₀ I). -/
def ackermann (A : Mat) (B : Vec) (p₁ p₀ : Rat) : Vec :=
  ((desired A p₁ p₀).row ((kalman A B).inv.row ⟨0,1⟩)).scale (-1)

theorem inverse_correct (A : Mat) (h : A.det ≠ 0) :
    A.inv.mul A = eye ∧ A.mul A.inv = eye := by
  have hi := Rat.inv_mul_cancel _ h
  unfold Mat.det at hi
  simp only [Mat.inv, Mat.scale, Mat.mul, Mat.adj, Mat.det, eye, Mat.mk.injEq]
  grind only

theorem char_formula (A : Mat) (z : Rat) : charPoly A z = z^2 - A.tr*z + A.det := by
  simp only [charPoly, Mat.det, Mat.tr, Mat.sub, Mat.scale, eye]; grind only

/-- The linear map from feedback gains to increments of trace and determinant. -/
def increments (A : Mat) (B : Vec) := (columns B (A.adj.act B)).transpose
def request (A : Mat) (p₁ p₀ : Rat) : Vec := ⟨-p₁-A.tr,p₀-A.det⟩

theorem increments_det (A : Mat) (B : Vec) :
    (increments A B).det = -(kalman A B).det := by
  simp only [increments, Mat.det, Mat.adj, Mat.act, Mat.transpose, kalman, columns]
  grind only

theorem gain_increments (A : Mat) (B K : Vec) :
    (increments A B).act K = ⟨(closed A B K).tr-A.tr, (closed A B K).det-A.det⟩ := by
  simp only [increments, Mat.adj, Mat.act, Mat.transpose, columns, closed, outer,
    Mat.add, Mat.tr, Mat.det, Vec.mk.injEq]
  grind only

theorem places_iff (A : Mat) (B K : Vec) (p₁ p₀ : Rat) :
    Places A B K p₁ p₀ ↔ (increments A B).act K = request A p₁ p₀ := by
  rw [gain_increments, request, Vec.mk.injEq]
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    rw [char_formula] at h₀ h₁
    grind only
  · intro h z
    rw [char_formula]
    grind only

private theorem scaled_ackermann (A : Mat) (B : Vec) (p₁ p₀ : Rat) :
    (increments A B).act (ackermann A B p₁ p₀) =
      (request A p₁ p₀).scale ((kalman A B).det⁻¹ * (kalman A B).det) := by
  simp only [increments, ackermann, request, Mat.inv, Mat.row, Mat.transpose, Mat.adj, desired,
    Mat.act, Mat.mul, Mat.add, Mat.scale, eye, kalman, columns, Mat.det, Mat.tr, Vec.scale, Vec.mk.injEq]
  grind only

theorem ackermann_places (h : Controllable A B) (p₁ p₀ : Rat) :
    Places A B (ackermann A B p₁ p₀) p₁ p₀ := by
  rw [places_iff, scaled_ackermann, Rat.inv_mul_cancel _ h]
  simp only [Vec.scale, Rat.one_mul]


private theorem act_injective {M : Mat} (h : M.det ≠ 0) {v w : Vec} (e : M.act v = M.act w) :
    v = w := by
  have inv (z : Vec) : M.inv.act (M.act z) = z := by
    have eq (L : Mat) : L.act (M.act z) = (L.mul M).act z := by
      simp only [Mat.mul, Mat.act, Vec.mk.injEq]; grind only
    rw [eq, (inverse_correct M h).1]
    simp only [eye, Mat.act, Rat.zero_mul, Rat.one_mul, Rat.add_zero, Rat.zero_add]
  exact (inv v).symm.trans ((congrArg M.inv.act e).trans (inv w))

theorem ackermann_unique (h : Controllable A B) (p₁ p₀ : Rat) (K : Vec) :
    Places A B K p₁ p₀ ↔ K = ackermann A B p₁ p₀ := by
  have ha := ackermann_places h p₁ p₀
  constructor
  · intro hk
    rw [places_iff] at hk ha
    have hin : (increments A B).det ≠ 0 := by
      rw [increments_det]
      unfold Controllable at h
      grind only
    exact act_injective hin (hk.trans ha.symm)
  · rintro rfl; exact ha

private theorem det_columns (M : Mat) (v w : Vec) :
    (columns (M.act v) (M.act w)).det = M.det * (columns v w).det := by
  simp only [columns, Mat.act, Mat.det]
  grind only

/-- Two independent target increments force a nonsingular Kalman matrix. -/
theorem controllable_of_arbitrary (h : ∀ p₁ p₀ : Rat, ∃ K, Places A B K p₁ p₀) :
    Controllable A B := by
  obtain ⟨K,hk⟩ := h (-A.tr-1) A.det
  obtain ⟨L,hl⟩ := h (-A.tr) (A.det+1)
  rw [places_iff,show request A (-A.tr-1) A.det = ⟨1,0⟩ by
    simp only [request,Vec.mk.injEq]; grind only] at hk
  rw [places_iff,show request A (-A.tr) (A.det+1) = ⟨0,1⟩ by
    simp only [request,Vec.mk.injEq]; grind only] at hl
  have eq := det_columns (increments A B) K L
  rw [hk,hl,increments_det,show (columns ⟨1,0⟩ ⟨0,1⟩).det = 1 by decide +kernel] at eq
  intro hz
  rw [hz,Rat.neg_zero,Rat.zero_mul] at eq
  exact (by decide : (1:Rat) ≠ 0) eq

theorem kalman_iff_pole_placement (A : Mat) (B : Vec) :
    (kalman A B).det ≠ 0 ↔
      ∀ p₁ p₀ : Rat, ∃ K : Vec, ∀ z : Rat,
        ((eye.scale z).sub (closed A B K)).det = z^2+p₁*z+p₀ :=
  ⟨fun h p₁ p₀ => ⟨_,ackermann_places h p₁ p₀⟩,controllable_of_arbitrary⟩

#print axioms feedback_step
#print axioms quad_nonneg
#print axioms pull_quad
#print axioms weight_pos
#print axioms riccati_quad
#print axioms bellman_step
#print axioms feedback_length
#print axioms finite_horizon
#print axioms deviation_zero_iff
#print axioms cost_lower_bound
#print axioms cost_eq_iff
#print axioms feedback_value
#print axioms optimal_iff_feedback
#print axioms unique_optimum
#print axioms loss_pd
#print axioms lyapunov_identity
#print axioms closed_loop_lyapunov
#print axioms strict_decrease
#print axioms lyapunov_schur
#print axioms closed_loop_schur
#print axioms inverse_correct
#print axioms char_formula
#print axioms increments_det
#print axioms gain_increments
#print axioms places_iff
#print axioms ackermann_places
#print axioms ackermann_unique
#print axioms controllable_of_arbitrary
#print axioms kalman_iff_pole_placement

end RiccatiControl

