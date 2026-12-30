import Std

/-!
# Low-degree interval stability and Jury tests

Coefficients are written in descending powers. The proofs use ordered-ring
identities, so they apply to Rat and also to factors over ordered extensions.
The corner argument for quartics clears denominators throughout.
-/
namespace Kharitonov

open Std Lean.Grind Lean.Grind.OrderedRing

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem addPos {x y : R} (hx : 0 < x) (hy : 0 < y) : 0 < x+y := by grind only
private theorem posL {x y : R} (h : 0 < x*y) (hy : 0 < y) : 0 < x := by
  rcases mul_pos_iff.mp h with h | h <;> grind only
private theorem posR {x y : R} (h : 0 < x*y) (hx : 0 < x) : 0 < y := by
  rcases mul_pos_iff.mp h with h | h <;> grind only
private theorem sqPos {x : R} (h : 0 < x) : 0 < x^2 := sq_pos (by grind only)
private theorem mulLe {x X y Y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) (a : x ≤ X) (b : y ≤ Y) :
    x*y ≤ X*Y := by
  have := mul_le_mul_of_nonneg_right a hy
  have := mul_le_mul_of_nonneg_left b (show 0 ≤ X by grind only)
  grind only

/-- Positive-leading Routh–Hurwitz tests, with all coefficient signs displayed. -/
def RH2 (a b c : R) : Prop := 0 < a ∧ 0 < b ∧ 0 < c
def RH3 (a b c d : R) : Prop := 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a*d < b*c
def delta (a b c d e : R) : R := b*c*d - a*d^2 - e*b^2
def RH4 (a b c d e : R) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < delta a b c d e

theorem routh3 (a b c d : R) :
    RH3 a b c d ↔ 0 < a ∧ 0 < b ∧ 0 < b*c-a*d ∧ 0 < d := by
  constructor
  · unfold RH3; grind only
  · rintro ⟨ha,hb,h,hd⟩
    have := mul_pos ha hd
    exact ⟨ha,hb,posR (by grind only) hb,hd,by grind only⟩

theorem routh4 (a b c d e : R) :
    RH4 a b c d e ↔ 0 < a ∧ 0 < b ∧ 0 < b*c-a*d ∧ 0 < delta a b c d e ∧ 0 < e := by
  have aux (he : 0 < e) (hb : 0 < b) (h : 0 < delta a b c d e) : 0 < (b*c-a*d)*d := by
    have hp := mul_pos he (sqPos hb)
    rw [show (b*c-a*d)*d = delta a b c d e + e*b^2 by unfold delta; grind only]
    exact addPos h hp
  constructor
  · rintro ⟨ha,hb,_,hd,he,h⟩
    exact ⟨ha,hb,posL (aux he hb h) hd,h,he⟩
  · rintro ⟨ha,hb,h₂,h,he⟩
    have hd := posR (aux he hb h) h₂
    have := mul_pos ha hd
    exact ⟨ha,hb,posR (by grind only) hb,hd,he,h⟩

def eval2 (a b c x : R) := (a*x+b)*x+c
def eval3 (a b c d x : R) := ((a*x+b)*x+c)*x+d
def eval4 (a b c d e x : R) := (((a*x+b)*x+c)*x+d)*x+e

private theorem horner {a b x : R} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) :
    0 < a*x+b := by
  have := mul_nonneg (le_of_lt ha) hx
  grind only

theorem eval3_pos {a b c d x : R} (h : RH3 a b c d) (hx : 0 ≤ x) :
    0 < eval3 a b c d x := by
  obtain ⟨ha,hb,hc,hd,_⟩ := h
  exact horner (horner (horner ha hb hx) hc hx) hd hx

theorem eval4_pos {a b c d e x : R} (h : RH4 a b c d e) (hx : 0 ≤ x) :
    0 < eval4 a b c d e x := by
  obtain ⟨ha,hb,hc,hd,he,_⟩ := h
  exact horner (horner (horner (horner ha hb hx) hc hx) hd hx) he hx

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem factor3_eval (l u v w x : R) :
    eval3 l (l*(u+v)) (l*(u*v+w)) (l*(u*w)) x =
      l*(x+u)*(x^2+v*x+w) := by unfold eval3; grind only

/-- Exact criterion for a given factorization l (s+u) (s²+v s+w).
The interval theorem does not assume that such factors are rational. -/
theorem factor3 (l u v w : R) (hl : 0 < l) :
    RH3 l (l*(u+v)) (l*(u*v+w)) (l*(u*w)) ↔ 0 < u ∧ 0 < v ∧ 0 < w := by
  have eq : l*(u+v)*(l*(u*v+w))-l*(l*(u*w)) = l^2 * (v*(u*(u+v)+w)) := by grind only
  constructor
  · intro h
    have hu : 0 < u := by
      by_cases h' : 0 < u
      · exact h'
      · have hz := eval3_pos h (show 0 ≤ -u by grind only)
        rw [factor3_eval, show l*(-u+u)*((-u)^2+v*(-u)+w) = 0 by grind only] at hz
        grind only
    obtain ⟨_,hb,_,hd,ht⟩ := h
    have hw := posR (posR hd hl) hu
    have hv : 0 < v*(u*(u+v)+w) := posR (by rw [← eq]; grind only) (sqPos hl)
    exact ⟨hu,posL hv (addPos (mul_pos hu (posR hb hl)) hw),hw⟩
  · rintro ⟨hu,hv,hw⟩
    have hb := addPos hu hv
    have ht := mul_pos (sqPos hl) (mul_pos hv (addPos (mul_pos hu hb) hw))
    rw [← eq] at ht
    exact ⟨hl,mul_pos hl hb,mul_pos hl (addPos (mul_pos hu hv) hw),
      mul_pos hl (mul_pos hu hw),by grind only⟩

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem factor4_eval (l u v w t x : R) :
    eval4 l (l*(u+w)) (l*(v+t+u*w)) (l*(u*t+w*v)) (l*(v*t)) x =
      l*(x^2+u*x+v)*(x^2+w*x+t) := by unfold eval4; grind only

/-- A quartic product is Hurwitz exactly when both monic quadratic factors are. -/
theorem factor4 (l u v w t : R) (hl : 0 < l) :
    RH4 l (l*(u+w)) (l*(v+t+u*w)) (l*(u*t+w*v)) (l*(v*t)) ↔
    0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < t := by
  have eq : delta l (l*(u+w)) (l*(v+t+u*w)) (l*(u*t+w*v)) (l*(v*t)) =
      (l*l*l) * ((u*w)*((v-t)^2+(u+w)*(u*t+w*v))) := by unfold delta; grind only
  have hl3 := mul_pos (mul_pos hl hl) hl
  have br (hb : 0 < u+w) (hd : 0 < u*t+w*v) : 0 < (v-t)^2+(u+w)*(u*t+w*v) := by
    have := mul_pos hb hd
    have := sq_nonneg (a := v-t)
    grind only
  constructor
  · rintro ⟨_,hb,_,hd,he,h⟩
    rw [eq] at h
    have hsum := posR hb hl
    have hcross := posR hd hl
    have hprod := posL (posR h hl3) (br hsum hcross)
    have both : 0 < u ∧ 0 < w := by
      rcases mul_pos_iff.mp hprod with a | a <;> grind only
    rcases mul_pos_iff.mp (posR he hl) with ⟨hv,ht⟩ | ⟨hv,ht⟩
    · exact ⟨both.1,hv,both.2,ht⟩
    · have := mul_neg_of_pos_of_neg both.1 ht
      have := mul_neg_of_pos_of_neg both.2 hv
      grind only
  · rintro ⟨hu,hv,hw,ht⟩
    have hb := addPos hu hw
    have hd := addPos (mul_pos hu ht) (mul_pos hw hv)
    refine ⟨hl,mul_pos hl hb,mul_pos hl (addPos (addPos hv ht) (mul_pos hu hw)),
      mul_pos hl hd,mul_pos hl (mul_pos hv ht),?_⟩
    rw [eq]
    exact mul_pos hl3 (mul_pos (mul_pos hu hw) (br hb hd))


/-! ## Four-corner reduction -/

structure Band (R : Type) [LE R] where
  lo : R
  hi : R
  valid : lo ≤ hi

def Band.Has (A : Band R) (x : R) := A.lo ≤ x ∧ x ≤ A.hi

omit [CommRing R] [OrderedRing R] [LT R] [LawfulOrderLT R] in
private theorem low (A : Band R) : A.Has A.lo := ⟨le_refl _, A.valid⟩
omit [CommRing R] [OrderedRing R] [LT R] [LawfulOrderLT R] in
private theorem high (A : Band R) : A.Has A.hi := ⟨A.valid, le_refl _⟩

def Robust3 (A B C D : Band R) : Prop :=
  ∀ a b c d, A.Has a → B.Has b → C.Has c → D.Has d → RH3 a b c d

def Robust4 (A B C D E : Band R) : Prop :=
  ∀ a b c d e, A.Has a → B.Has b → C.Has c → D.Has d → E.Has e → RH4 a b c d e

/-- The signs --++, ++--, -++-, +--+ are read from constant term up. -/
def Corners3 (A B C D : Band R) : Prop :=
  RH3 A.hi B.hi C.lo D.lo ∧
  RH3 A.lo B.lo C.hi D.hi ∧
  RH3 A.lo B.hi C.hi D.lo ∧
  RH3 A.hi B.lo C.lo D.hi

def Corners4 (A B C D E : Band R) : Prop :=
  RH4 A.lo B.hi C.hi D.lo E.lo ∧
  RH4 A.hi B.lo C.lo D.hi E.hi ∧
  RH4 A.lo B.lo C.hi D.hi E.lo ∧
  RH4 A.hi B.hi C.lo D.lo E.hi

theorem kharitonov3 (A B C D : Band R) :
    Robust3 A B C D ↔ Corners3 A B C D := by
  constructor
  · intro h
    exact ⟨h _ _ _ _ (high A) (high B) (low C) (low D),
           h _ _ _ _ (low A) (low B) (high C) (high D),
           h _ _ _ _ (low A) (high B) (high C) (low D),
           h _ _ _ _ (high A) (low B) (low C) (high D)⟩
  · rintro ⟨_,_,⟨ha,_,_,hd,_⟩,⟨_,hb,hc,_,h⟩⟩ a b c d ⟨al,ah⟩ ⟨bl,_⟩ ⟨cl,_⟩ ⟨dl,dh⟩
    have ap : 0 < a := by grind only
    have dp : 0 < d := by grind only
    have := mulLe (le_of_lt ap) (le_of_lt dp) ah dh
    have := mulLe (le_of_lt hb) (le_of_lt hc) bl cl
    exact ⟨ap,by grind only,by grind only,dp,by grind only⟩

/-- Comparing two values of delta after clearing squared denominators.
The sign of the secant slope decides which endpoint gives a lower bound. -/
private theorem compareDelta {a b c d e u v : R} (hd : 0 < d) (hv : 0 < v)
    (h : 0 < delta a u c v e)
    (hsec : 0 ≤ (b*v-u*d)*(c*d*v-e*(b*v+u*d))) : 0 < delta a b c d e := by
  have identity : v^2 * delta a b c d e =
      d^2 * delta a u c v e + (b*v-u*d)*(c*d*v-e*(b*v+u*d)) := by
    unfold delta; grind only
  apply posR _ (sqPos hv)
  rw [identity]
  have := mul_pos (sqPos hd) h
  grind only

private theorem deltaRange {a b c d e u v U V : R}
    (h₀ : 0 < delta a u c V e) (h₁ : 0 < delta a U c v e)
    (hu : 0 < u) (hv : 0 < v) (he : 0 < e)
    (bu : u ≤ b) (bU : b ≤ U) (dv : v ≤ d) (dV : d ≤ V) :
    0 < delta a b c d e := by
  have hd : 0 < d := by grind only
  have hb : 0 < b := by grind only
  have hV : 0 < V := by grind only
  by_cases hs : 0 ≤ c*d*V-e*(b*V+u*d)
  · have := mulLe (le_of_lt hu) (le_of_lt hd) bu dV
    exact compareDelta hd hV h₀ (mul_nonneg (by grind only) hs)
  · have hsep : 0 ≤ U*V-u*v := by
      have := mulLe (le_of_lt hu) (le_of_lt hv)
        (show u ≤ U by grind only) (show v ≤ V by grind only)
      grind only
    have hn := mul_neg_of_pos_of_neg hv (show c*d*V-e*(b*V+u*d) < 0 by grind only)
    have hp := mul_nonneg (le_of_lt (mul_pos he hd)) hsep
    have eq : V*(c*d*v-e*(b*v+U*d)) =
        v*(c*d*V-e*(b*V+u*d)) - e*d*(U*V-u*v) := by grind only
    have hr : c*d*v-e*(b*v+U*d) ≤ 0 := by
      by_cases h : 0 ≤ c*d*v-e*(b*v+U*d)
      · have hh := mul_nonneg (le_of_lt hV) h
        rw [eq] at hh
        grind only
      · grind only
    have := mulLe (le_of_lt hb) (le_of_lt hv) bU dv
    exact compareDelta hd hv h₁ (mul_nonneg_of_nonpos_of_nonpos (by grind only) hr)

private theorem deltaMono {a A b c C d e E : R} (hb : 0 < b) (hd : 0 < d)
    (ha : a ≤ A) (hc : C ≤ c) (he : e ≤ E)
    (h : 0 < delta A b C d E) : 0 < delta a b c d e := by
  have := mul_le_mul_of_nonneg_right ha (sq_nonneg (a := d))
  have := mul_le_mul_of_nonneg_right he (sq_nonneg (a := b))
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (le_of_lt hb)) (le_of_lt hd)
  unfold delta at *
  grind only

/-- For fixed worst even coefficients, the ratio of the odd coefficients
ranges between two opposite corners. This includes singleton intervals. -/
theorem kharitonov4 (A B C D E : Band R) :
    Robust4 A B C D E ↔ Corners4 A B C D E := by
  constructor
  · intro h
    exact ⟨h _ _ _ _ _ (low A) (high B) (high C) (low D) (low E),
           h _ _ _ _ _ (high A) (low B) (low C) (high D) (high E),
           h _ _ _ _ _ (low A) (low B) (high C) (high D) (low E),
           h _ _ _ _ _ (high A) (high B) (low C) (low D) (high E)⟩
  · rintro ⟨⟨ha,_,_,hd,he,_⟩,⟨_,hb,hc,_,hE,h₀⟩,_,⟨_,_,_,_,_,h₁⟩⟩
      a b c d e ⟨al,ah⟩ ⟨bl,bh⟩ ⟨cl,_⟩ ⟨dl,dh⟩ ⟨el,eh⟩
    have bp : 0 < b := by grind only
    have dp : 0 < d := by grind only
    exact ⟨by grind only,bp,by grind only,dp,by grind only,
      deltaMono bp dp ah cl eh (deltaRange h₀ h₁ hb hd hE bl bh dl dh)⟩


/-! ## Schur reduction and the Jury inequalities

For the leading and trailing coefficients a,c the first step replaces p by
(a p(z) − c z^n p(1/z))/z. Each step strictly contracts the end coefficient.
The bilinear-transform results below use a separate continuous-time test.
-/

def Schur1 (a b : R) : Prop := 0 < a ∧ -a < b ∧ b < a
def Schur2 (a b c : R) : Prop :=
  Schur1 a c ∧ Schur1 (a^2-c^2) (a*b-c*b)
def Schur3 (a b c d : R) : Prop :=
  Schur1 a d ∧ Schur2 (a^2-d^2) (a*b-d*c) (a*c-d*b)

def Jury2 (a b c : R) : Prop := c < a ∧ 0 < a+b+c ∧ 0 < a-b+c
def Jury3 (a b c d : R) : Prop :=
  -a < d ∧ d < a ∧ 0 < a+b+c+d ∧ 0 < a-b+c-d ∧ 0 < a^2-d^2-a*c+b*d

private theorem diffSq {a c : R} (h : Schur1 a c) : 0 < a^2-c^2 := by
  obtain ⟨_,l,r⟩ := h
  rw [show a^2-c^2 = (a-c)*(a+c) by grind only]
  exact mul_pos (by grind only) (by grind only)

theorem schur_iff_jury2 (a b c : R) : Schur2 a b c ↔ Jury2 a b c := by
  have id1 : (a-c)*(a+b+c) = (a^2-c^2)+(a*b-c*b) := by grind only
  have id2 : (a-c)*(a-b+c) = (a^2-c^2)-(a*b-c*b) := by grind only
  constructor
  · rintro ⟨⟨_,_,hc⟩,_,h₁,h₂⟩
    have hp : 0 < a-c := by grind only
    exact ⟨hc,posR (by rw [id1]; grind only) hp,posR (by rw [id2]; grind only) hp⟩
  · rintro ⟨hc,h₁,h₂⟩
    have ht : Schur1 a c := by unfold Schur1; grind only
    have hp : 0 < a-c := by grind only
    have u := mul_pos hp h₁
    have v := mul_pos hp h₂
    rw [id1] at u
    rw [id2] at v
    exact ⟨ht,diffSq ht,by grind only,by grind only⟩

theorem schur_iff_jury3 (a b c d : R) : Schur3 a b c d ↔ Jury3 a b c d := by
  have id1 : (a^2-d^2)+(a*b-d*c)+(a*c-d*b) = (a-d)*(a+b+c+d) := by grind only
  have id2 : (a^2-d^2)-(a*b-d*c)+(a*c-d*b) = (a+d)*(a-b+c-d) := by grind only
  rw [Schur3, schur_iff_jury2, Jury2, id1, id2]
  constructor
  · rintro ⟨⟨_,hl,hr⟩,ht,u,v⟩
    have id3 : a^2-d^2-a*c+b*d = (a^2-d^2)-(a*c-d*b) := by grind only
    exact ⟨hl,hr,posR u (by grind only),posR v (by grind only),by rw [id3]; grind only⟩
  · rintro ⟨hl,hr,u,v,h⟩
    have id3 : a^2-d^2-a*c+b*d = (a^2-d^2)-(a*c-d*b) := by grind only
    rw [id3] at h
    exact ⟨⟨by grind only,hl,hr⟩,by grind only,mul_pos (by grind only) u,
      mul_pos (by grind only) v⟩

/-- The monic degree-two test in the original coefficients. -/
theorem jury2 (a₁ a₀ : R) : Schur2 1 a₁ a₀ ↔
    -1 < a₀ ∧ a₀ < 1 ∧ 0 < 1+a₁+a₀ ∧ 0 < 1-a₁+a₀ := by
  rw [schur_iff_jury2, Jury2]; grind only

/-- The monic degree-three test in the original coefficients. -/
theorem jury3 (a₂ a₁ a₀ : R) : Schur3 1 a₂ a₁ a₀ ↔
    -1 < a₀ ∧ a₀ < 1 ∧ 0 < 1+a₂+a₁+a₀ ∧ 0 < 1-a₂+a₁-a₀ ∧
      0 < 1-a₀^2-a₁+a₂*a₀ := by
  rw [schur_iff_jury3, Jury3, show (1:R)^2 = 1 by grind only,
    show (1:R)*a₁ = a₁ by grind only]

/-! ## Cayley map z(1−s) = 1+s -/

def Cayley2 (a b c : R) : Prop := RH2 (a-b+c) (2*(a-c)) (a+b+c)
def Cayley3 (a b c d : R) : Prop :=
  RH3 (a-b+c-d) (3*a-b-c+3*d) (3*a+b-c-3*d) (a+b+c+d)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem bilinear2 (a b c s : R) :
    eval2 (a-b+c) (2*(a-c)) (a+b+c) s =
      a*(1+s)^2 + b*(1+s)*(1-s) + c*(1-s)^2 := by
  unfold eval2; grind only

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem bilinear3 (a b c d s : R) :
    eval3 (a-b+c-d) (3*a-b-c+3*d) (3*a+b-c-3*d) (a+b+c+d) s =
      a*(1+s)^3 + b*(1+s)^2*(1-s) + c*(1+s)*(1-s)^2 + d*(1-s)^3 := by
  unfold eval3; grind only

/-- Complex coordinates z=x+iy and s=u+iv with z(1−s)=1+s.
The open unit disk corresponds exactly to the open left half-plane. -/
theorem cayley_disk (x y u v : R)
    (hr : x*(1-u)+y*v = 1+u) (hi : y*(1-u)-x*v = v) :
    x^2+y^2 < 1 ↔ u < 0 := by
  have he : ((1-u)^2+v^2)*(x^2+y^2-1) = 4*u := by
    calc
      _ = (x*(1-u)+y*v)^2+(y*(1-u)-x*v)^2 - ((1-u)^2+v^2) := by grind only
      _ = _ := by rw [hr,hi]; grind only
  have hp : 0 < (1-u)^2+v^2 := by
    have h₁ := sq_nonneg (a := 1-u)
    have h₂ := sq_nonneg (a := v)
    by_cases hz : (1-u)^2+v^2 = 0
    · rw [hz, show (0:R)*(x^2+y^2-1) = 0 by grind only] at he
      have hu : u = 0 := by grind only
      rw [hu, show ((1:R)-0)^2 = 1 by grind only] at hz
      grind only
    · grind only
  constructor
  · intro h
    have := mul_neg_of_pos_of_neg hp (show x^2+y^2-1 < 0 by grind only)
    grind only
  · intro h
    by_cases ht : x^2+y^2 < 1
    · exact ht
    · have := mul_nonneg (le_of_lt hp) (show 0 ≤ x^2+y^2-1 by grind only)
      grind only

theorem cayley_iff_jury2 (a b c : R) : Cayley2 a b c ↔ Jury2 a b c := by
  unfold Cayley2 RH2 Jury2; grind only

theorem cayley_iff_jury3 (a b c d : R) : Cayley3 a b c d ↔ Jury3 a b c d := by
  let A := a-b+c-d
  let B := 3*a-b-c+3*d
  let C := 3*a+b-c-3*d
  let D := a+b+c+d
  let F := a^2-d^2-a*c+b*d
  have disc : B*C-A*D = 8*F := by unfold A B C D F; grind only
  change RH3 A B C D ↔ -a < d ∧ d < a ∧ 0 < D ∧ 0 < A ∧ 0 < F
  constructor
  · rintro ⟨hA,hB,hC,hD,h⟩
    have h₁ : 0 < A+C := addPos hA hC
    have h₂ : 0 < B+D := addPos hB hD
    have hf : 0 < F := by grind only
    unfold A C at h₁
    unfold B D at h₂
    exact ⟨by grind only,by grind only,hD,hA,hf⟩
  · rintro ⟨hl,hr,hD,hA,hf⟩
    have hp : 0 < a+d := by grind only
    have hm : 0 < a-d := by grind only
    have hb : (a-d)*B = (a+d)*A+2*F := by unfold A B F; grind only
    have hc : (a+d)*C = (a-d)*D+2*F := by unfold C D F; grind only
    have hf' : 0 < 2*F := by grind only
    exact ⟨hA,posR (by rw [hb]; exact addPos (mul_pos hp hA) hf') hm,
      posR (by rw [hc]; exact addPos (mul_pos hm hD) hf') hp,hD,by grind only⟩

theorem schur_cayley2 (a b c : R) : Schur2 a b c ↔ Cayley2 a b c :=
  (schur_iff_jury2 a b c).trans (cayley_iff_jury2 a b c).symm

theorem schur_cayley3 (a b c d : R) : Schur3 a b c d ↔ Cayley3 a b c d :=
  (schur_iff_jury3 a b c d).trans (cayley_iff_jury3 a b c d).symm


/-! ## Interpreting the inequalities on real roots and conjugate pairs

A quadratic factor records either two real roots or the pair x ± i y.
The results apply whenever such factors are given, including over ordered
extensions. In particular, the interval tests never require finding roots.
-/

inductive Pair (R : Type) where
  | real (x y : R)
  | conj (x y : R)

namespace Pair

def linear : Pair R → R
  | real x y => -(x+y)
  | conj x _ => -2*x

def constant : Pair R → R
  | real x y => x*y
  | conj x y => x^2+y^2

def Left : Pair R → Prop
  | real x y => x < 0 ∧ y < 0
  | conj x _ => x < 0

def Disk : Pair R → Prop
  | real x y => (-1 < x ∧ x < 1) ∧ (-1 < y ∧ y < 1)
  | conj x y => x^2+y^2 < 1

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem eval_real (x y s : R) :
    eval2 1 (real x y).linear (real x y).constant s = (s-x)*(s-y) := by
  simp only [eval2, linear, constant]; grind only

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem eval_conj (x y s : R) :
    eval2 1 (conj x y).linear (conj x y).constant s = (s-x)^2+y^2 := by
  simp only [eval2, linear, constant]; grind only

theorem left_iff (p : Pair R) : 0 < p.linear ∧ 0 < p.constant ↔ p.Left := by
  cases p with
  | real x y =>
    simp only [linear, constant, Left, mul_pos_iff]
    grind only
  | conj x y =>
    simp only [linear, constant, Left]
    constructor
    · grind only
    · intro hx
      have := sq_pos (a := x) (by grind only)
      have := sq_nonneg (a := y)
      grind only

private theorem below (x y : R) (hm : 0 < (1-x)*(1-y)) (hp : x*y < 1) :
    x < 1 ∧ y < 1 := by
  rcases mul_pos_iff.mp hm with h | ⟨hx,hy⟩
  · grind only
  · have := mul_lt_mul_of_pos_right (show 1 < x by grind only) (show 0 < y by grind only)
    rw [show (1:R)*y = y by grind only] at this
    grind only

theorem disk_iff (p : Pair R) : Schur2 1 p.linear p.constant ↔ p.Disk := by
  rw [schur_iff_jury2, Jury2]
  cases p with
  | real x y =>
    simp only [linear, constant, Disk]
    rw [show 1 + -(x+y) + x*y = (1-x)*(1-y) by grind only,
        show 1 - -(x+y) + x*y = (1+x)*(1+y) by grind only]
    constructor
    · rintro ⟨hp,hm,hu⟩
      have hi := below x y hm hp
      have lo := below (-x) (-y) (by
        rw [show (1- -x)*(1- -y) = (1+x)*(1+y) by grind only]; exact hu)
        (by rw [show -x * -y = x*y by grind only]; exact hp)
      grind only
    · rintro ⟨⟨xl,xh⟩,yl,yh⟩
      have h₁ : 0 < (1-x)*(1+y) := mul_pos (by grind only) (by grind only)
      have h₂ : 0 < (1+x)*(1-y) := mul_pos (by grind only) (by grind only)
      have h := addPos h₁ h₂
      rw [show (1-x)*(1+y)+(1+x)*(1-y) = 2-2*(x*y) by grind only] at h
      exact ⟨by grind only,mul_pos (by grind only) (by grind only),
        mul_pos (by grind only) (by grind only)⟩
  | conj x y =>
    simp only [linear, constant, Disk]
    constructor
    · exact And.left
    · intro h
      have hy := sq_nonneg (a := y)
      have hx : x ≠ 1 ∧ x ≠ -1 := by
        constructor
        · intro he; rw [he,show (1:R)^2 = 1 by grind only] at h; grind only
        · intro he; rw [he,show (-1:R)^2 = 1 by grind only] at h; grind only
      have := sq_pos (a := 1-x) (by grind only)
      have := sq_pos (a := 1+x) (by grind only)
      rw [show 1 + -2*x + (x^2+y^2) = (1-x)^2 + y^2 by grind only,
          show 1 - -2*x + (x^2+y^2) = (1+x)^2 + y^2 by grind only]
      grind only

end Pair

theorem hurwitz3_roots (l r : R) (hl : 0 < l) (p : Pair R) :
    RH3 l (l*(-r+p.linear)) (l*(-r*p.linear+p.constant)) (l*(-r*p.constant)) ↔
      r < 0 ∧ p.Left := by
  rw [factor3 _ _ _ _ hl, Pair.left_iff]
  grind only

theorem hurwitz4_roots (l : R) (hl : 0 < l) (p q : Pair R) :
    RH4 l (l*(p.linear+q.linear)) (l*(p.constant+q.constant+p.linear*q.linear))
      (l*(p.linear*q.constant+q.linear*p.constant)) (l*(p.constant*q.constant)) ↔
      p.Left ∧ q.Left := by
  rw [factor4 _ _ _ _ _ hl, ← Pair.left_iff, ← Pair.left_iff]
  grind only


/-- Multiplication of a linear and a quadratic polynomial, with the
orientation of the linear factor fixed by its value at 1. -/
private theorem linear_quad (l k m n p : R) (h : 0 < l+k) :
    RH3 (l*m) (l*n+k*m) (l*p+k*n) (k*p) ↔
      0 < l ∧ 0 < k ∧ RH2 m n p := by
  have detId : (l*n+k*m)*(l*p+k*n) - (l*m)*(k*p) = n*(l*(l*p+k*n)+k^2*m) := by
    grind only
  constructor
  · rintro ⟨ha,hb,hc,hd,ht⟩
    rcases mul_pos_iff.mp ha with ⟨hl,hm⟩ | ⟨hl,hm⟩ <;>
      rcases mul_pos_iff.mp hd with ⟨hk,hp⟩ | ⟨hk,hp⟩
    · have ht' : 0 < n*(l*(l*p+k*n)+k^2*m) := by rw [← detId]; grind only
      exact ⟨hl,hk,hm,posL ht' (addPos (mul_pos hl hc) (mul_pos (sqPos hk) hm)),hp⟩
    · have := mul_neg_of_neg_of_pos hk hm
      have hn : 0 < n := posR (by grind only) hl
      have := mul_neg_of_pos_of_neg hl hp
      have := mul_neg_of_neg_of_pos hk hn
      grind only
    · have := mul_neg_of_neg_of_pos hl hp
      have hn : 0 < n := posR (by grind only) hk
      have := mul_neg_of_pos_of_neg hk hm
      have := mul_neg_of_neg_of_pos hl hn
      grind only
    · grind only
  · rintro ⟨hl,hk,hm,hn,hp⟩
    have hc := addPos (mul_pos hl hp) (mul_pos hk hn)
    have ht := mul_pos hn (addPos (mul_pos hl hc) (mul_pos (sqPos hk) hm))
    rw [← detId] at ht
    exact ⟨mul_pos hl hm,addPos (mul_pos hl hn) (mul_pos hk hm),hc,mul_pos hk hp,
      by grind only⟩

/-- The Schur test for (z-r)(z²+bz+c) separates into the two factor tests. -/
theorem schur_factor3 (r b c : R) :
    Schur3 1 (b-r) (c-r*b) (-r*c) ↔ (-1 < r ∧ r < 1) ∧ Schur2 1 b c := by
  rw [schur_cayley3, schur_cayley2, Cayley3, Cayley2]
  rw [show 1-(b-r)+(c-r*b)- -r*c = (1+r)*(1-b+c) by grind only,
      show 3*1-(b-r)-(c-r*b)+3*(-r*c) =
        (1+r)*(2*(1-c))+(1-r)*(1-b+c) by grind only,
      show 3*1+(b-r)-(c-r*b)-3*(-r*c) =
        (1+r)*(1+b+c)+(1-r)*(2*(1-c)) by grind only,
      show 1+(b-r)+(c-r*b)+ -r*c = (1-r)*(1+b+c) by grind only,
      linear_quad _ _ _ _ _ (by grind only)]
  grind only

/-- Direct interpretation of the cubic test in terms of the roots. -/
theorem schur3_roots (r : R) (p : Pair R) :
    Schur3 1 (p.linear-r) (p.constant-r*p.linear) (-r*p.constant) ↔
      (-1 < r ∧ r < 1) ∧ p.Disk := by
  rw [schur_factor3, Pair.disk_iff]

/-- Real-axis positivity alone misses the roots ±i of (s+1)(s²+1). -/
theorem real_axis_insufficient :
    (∀ x : Rat, 0 ≤ x → 0 < eval3 1 1 1 1 x) ∧ ¬ RH3 (1:Rat) 1 1 1 := by
  constructor
  · intro x hx
    exact horner (horner (horner (by decide) (by decide) hx) (by decide) hx) (by decide) hx
  · unfold RH3; decide +kernel


omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem substitution2 (a b c s z : R) (h : z*(1-s) = 1+s) :
    eval2 (a-b+c) (2*(a-c)) (a+b+c) s = (1-s)^2 * eval2 a b c z := by
  rw [bilinear2, ← h]
  unfold eval2; grind only

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem substitution3 (a b c d s z : R) (h : z*(1-s) = 1+s) :
    eval3 (a-b+c-d) (3*a-b-c+3*d) (3*a+b-c-3*d) (a+b+c+d) s =
      (1-s)^3 * eval3 a b c d z := by
  rw [bilinear3, ← h]
  unfold eval3; grind only

/-! ## Executable rational tests -/

instance (A B C D : Band Rat) : Decidable (Corners3 A B C D) := by
  unfold Corners3 RH3; infer_instance
instance (A B C D E : Band Rat) : Decidable (Corners4 A B C D E) := by
  unfold Corners4 RH4; infer_instance
instance (a b c : Rat) : Decidable (Jury2 a b c) := by unfold Jury2; infer_instance
instance (a b c d : Rat) : Decidable (Jury3 a b c d) := by unfold Jury3; infer_instance

def check3 (A B C D : Band Rat) := decide (Corners3 A B C D)
def check4 (A B C D E : Band Rat) := decide (Corners4 A B C D E)
def checkDisk2 (a₁ a₀ : Rat) := decide (Jury2 1 a₁ a₀)
def checkDisk3 (a₂ a₁ a₀ : Rat) := decide (Jury3 1 a₂ a₁ a₀)

theorem check3_iff (A B C D : Band Rat) : check3 A B C D = true ↔ Robust3 A B C D := by
  simp [check3, kharitonov3]
theorem check4_iff (A B C D E : Band Rat) : check4 A B C D E = true ↔ Robust4 A B C D E := by
  simp [check4, kharitonov4]
theorem checkDisk2_iff (a₁ a₀ : Rat) : checkDisk2 a₁ a₀ = true ↔ Schur2 1 a₁ a₀ := by
  simp [checkDisk2, schur_iff_jury2]
theorem checkDisk3_iff (a₂ a₁ a₀ : Rat) : checkDisk3 a₂ a₁ a₀ = true ↔ Schur3 1 a₂ a₁ a₀ := by
  simp [checkDisk3, schur_iff_jury3]

#print axioms routh3
#print axioms routh4
#print axioms eval3_pos
#print axioms eval4_pos
#print axioms factor3_eval
#print axioms factor3
#print axioms factor4_eval
#print axioms factor4
#print axioms kharitonov3
#print axioms kharitonov4
#print axioms schur_iff_jury2
#print axioms schur_iff_jury3
#print axioms jury2
#print axioms jury3
#print axioms bilinear2
#print axioms bilinear3
#print axioms cayley_disk
#print axioms cayley_iff_jury2
#print axioms cayley_iff_jury3
#print axioms schur_cayley2
#print axioms schur_cayley3
#print axioms Pair.eval_real
#print axioms Pair.eval_conj
#print axioms Pair.left_iff
#print axioms Pair.disk_iff
#print axioms hurwitz3_roots
#print axioms hurwitz4_roots
#print axioms schur_factor3
#print axioms schur3_roots
#print axioms real_axis_insufficient
#print axioms substitution2
#print axioms substitution3
#print axioms check3_iff
#print axioms check4_iff
#print axioms checkDisk2_iff
#print axioms checkDisk3_iff

end Kharitonov

