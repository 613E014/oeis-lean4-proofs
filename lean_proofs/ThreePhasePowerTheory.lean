import Std

/-!
# Exact three-phase transformations

The primitive cube root is represented algebraically in the basis 1, ω.
The Fortescue columns are zero, positive, negative sequence in that order.
The Clarke β coordinate is the conventional amplitude-invariant β divided
by √3, so both the matrix and its power weights have rational entries.
-/

namespace ThreePhase

/-- The rational pair (a,b) denotes a + bω. -/
structure E where
  a : Rat
  b : Rat
  deriving DecidableEq, Repr

namespace E

def scalar (r : Rat) : E := ⟨r,0⟩
def ω : E := ⟨0,1⟩

instance : NatCast E := ⟨fun n => scalar n⟩
instance : IntCast E := ⟨fun i => scalar i⟩
instance (n : Nat) : OfNat E n := ⟨scalar n⟩
instance : Add E := ⟨fun z w => ⟨z.a+w.a,z.b+w.b⟩⟩
instance : Neg E := ⟨fun z => ⟨-z.a,-z.b⟩⟩
instance : Sub E := ⟨fun z w => z + -w⟩
instance : Mul E := ⟨fun z w =>
  ⟨z.a*w.a-z.b*w.b,z.a*w.b+z.b*w.a-z.b*w.b⟩⟩

private def power (z : E) : Nat → E
  | 0 => 1
  | n+1 => power z n * z

instance : Pow E Nat := ⟨power⟩

private theorem coord {z w : E} (ha : z.a = w.a) (hb : z.b = w.b) : z = w := by
  cases z; cases w; simp_all

private theorem add_a (z w : E) : (z+w).a = z.a+w.a := rfl
private theorem add_b (z w : E) : (z+w).b = z.b+w.b := rfl
private theorem neg_a (z : E) : (-z).a = -z.a := rfl
private theorem neg_b (z : E) : (-z).b = -z.b := rfl
private theorem mul_a (z w : E) : (z*w).a = z.a*w.a-z.b*w.b := rfl
private theorem mul_b (z w : E) : (z*w).b = z.a*w.b+z.b*w.a-z.b*w.b := rfl
private theorem lit_a (n : Nat) : (OfNat.ofNat n : E).a = n := rfl
private theorem lit_b (n : Nat) : (OfNat.ofNat n : E).b = 0 := rfl

private theorem zero_a : (0:E).a = 0 := rfl
private theorem zero_b : (0:E).b = 0 := rfl
private theorem one_a : (1:E).a = 1 := rfl
private theorem one_b : (1:E).b = 0 := rfl

private theorem scaled_neg (i : Int) (z : E) : ((-i : Int) : E)*z = -((i:E)*z) := by
  change scalar (-i : Int) * z = -(scalar i * z)
  apply coord <;> simp only [mul_a,mul_b,neg_a,neg_b,scalar,Rat.intCast_neg] <;> grind only

instance eisensteinRing : Lean.Grind.CommRing E where
  nsmul := ⟨(· * ·)⟩
  zsmul := ⟨(· * ·)⟩
  add_zero := by
    intro z; apply coord <;> simp only [add_a,add_b,zero_a,zero_b,Rat.add_zero]
  add_comm := by
    intros; apply coord <;> simp only [add_a,add_b] <;> grind only
  add_assoc := by
    intros; apply coord <;> simp only [add_a,add_b] <;> grind only
  mul_assoc := by
    intros; apply coord <;> simp only [mul_a,mul_b] <;> grind only
  mul_comm := by
    intros; apply coord <;> simp only [mul_a,mul_b] <;> grind only
  mul_one := by
    intros; apply coord <;> simp only [mul_a,mul_b,one_a,one_b] <;> grind only
  one_mul := by
    intros; apply coord <;> simp only [mul_a,mul_b,one_a,one_b] <;> grind only
  zero_mul := by
    intros; apply coord <;> simp only [mul_a,mul_b,zero_a,zero_b] <;> grind only
  mul_zero := by
    intros; apply coord <;> simp only [mul_a,mul_b,zero_a,zero_b] <;> grind only
  right_distrib := by
    intros; apply coord <;> simp only [mul_a,mul_b,add_a,add_b] <;> grind only
  left_distrib := by
    intros; apply coord <;> simp only [mul_a,mul_b,add_a,add_b] <;> grind only
  neg_add_cancel := by
    intros; apply coord <;> simp only [add_a,add_b,neg_a,neg_b,zero_a,zero_b] <;> grind only
  pow_zero := by intro; rfl
  pow_succ := by intros; rfl
  ofNat_succ := by
    intro n
    apply coord <;> simp only [add_a,add_b,lit_a,lit_b,Rat.natCast_add,Rat.natCast_ofNat,one_a,one_b,Rat.add_zero]
  sub_eq_add_neg := by intros; rfl
  neg_zsmul := scaled_neg
  intCast_neg := by
    intro i
    change scalar (-i : Int) = -(scalar i)
    apply coord <;> simp only [scalar,neg_a,neg_b,Rat.intCast_neg,Rat.neg_zero]

def conj (z : E) : E := ⟨z.a-z.b,-z.b⟩
def norm (z : E) : Rat := z.a^2 - z.a*z.b + z.b^2

theorem scalar_inj {x y : Rat} : scalar x = scalar y ↔ x = y := by
  simp [scalar]

theorem scalar_add (x y : Rat) : scalar (x+y) = scalar x + scalar y := by
  apply coord <;> simp [add_a,add_b,scalar,Rat.add_zero]

theorem scalar_mul (x y : Rat) : scalar (x*y) = scalar x * scalar y := by
  apply coord <;> simp only [mul_a,mul_b,scalar] <;> grind only

theorem basis (z : E) : z = scalar z.a + scalar z.b * ω := by
  apply coord <;> simp only [add_a,add_b,mul_a,mul_b,ω,scalar] <;> grind only

theorem omega_eq : 1 + ω + ω^2 = 0 := by decide +kernel
theorem omega_cube : ω^3 = 1 := by decide +kernel
theorem omega_ne_one : ω ≠ 1 := by decide +kernel
theorem conj_omega : conj ω = ω^2 := by decide +kernel

theorem conj_scalar (x : Rat) : conj (scalar x) = scalar x := by
  apply coord <;> simp only [conj,scalar] <;> grind only

theorem conj_invol (z : E) : conj (conj z) = z := by
  apply coord <;> simp only [conj] <;> grind only

theorem conj_add (z w : E) : conj (z+w) = conj z + conj w := by
  apply coord <;> simp only [add_a,add_b,conj] <;> grind only

theorem conj_mul (z w : E) : conj (z*w) = conj z * conj w := by
  apply coord <;> simp only [mul_a,mul_b,conj] <;> grind only

theorem norm_conj (z : E) : (conj z).norm = z.norm := by
  simp only [conj,norm]; grind only

theorem mul_conj (z : E) : z * z.conj = scalar z.norm := by
  apply coord <;> simp only [mul_a,mul_b,conj,scalar,norm] <;> grind only

theorem norm_mul (z w : E) : (z*w).norm = z.norm * w.norm := by
  simp only [norm,mul_a,mul_b]; grind only

theorem norm_doubled (z : E) : 2*z.norm = z.a^2 + z.b^2 + (z.a-z.b)^2 := by
  unfold norm; grind only

theorem norm_nonneg (z : E) : 0 ≤ z.norm := by
  have := norm_doubled z
  have := Lean.Grind.OrderedRing.sq_nonneg (a := z.a)
  have := Lean.Grind.OrderedRing.sq_nonneg (a := z.b)
  have := Lean.Grind.OrderedRing.sq_nonneg (a := z.a-z.b)
  grind only

theorem norm_eq_zero (z : E) : z.norm = 0 ↔ z = 0 := by
  constructor
  · intro h
    have := norm_doubled z
    have := Lean.Grind.OrderedRing.sq_nonneg (a := z.a)
    have := Lean.Grind.OrderedRing.sq_nonneg (a := z.b)
    have := Lean.Grind.OrderedRing.sq_nonneg (a := z.a-z.b)
    apply coord
    · change z.a = 0
      by_cases ha : z.a = 0
      · exact ha
      · have := Lean.Grind.OrderedRing.sq_pos ha; grind only
    · change z.b = 0
      by_cases hb : z.b = 0
      · exact hb
      · have := Lean.Grind.OrderedRing.sq_pos hb; grind only
  · rintro rfl; decide +kernel

theorem norm_pos {z : E} (hz : z ≠ 0) : 0 < z.norm :=
  Rat.lt_of_le_of_ne (norm_nonneg z) (Ne.symm (mt (norm_eq_zero z).mp hz))


instance : Inv E := ⟨fun z => z.conj * scalar z.norm⁻¹⟩
instance : Div E := ⟨fun z w => z * w⁻¹⟩

theorem inv_zero : (0:E)⁻¹ = 0 := by decide +kernel

theorem inverse {z : E} (hz : z ≠ 0) : z * z⁻¹ = 1 := by
  change z * (z.conj * scalar z.norm⁻¹) = 1
  rw [← Lean.Grind.Semiring.mul_assoc, mul_conj, ← scalar_mul,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (norm_pos hz))]
  rfl

theorem inverse_invol (z : E) : z⁻¹⁻¹ = z := by
  by_cases hz : z = 0
  · rw [hz,inv_zero,inv_zero]
  · have h := inverse hz
    have hi : z⁻¹ ≠ 0 := by
      intro he
      rw [he,Lean.Grind.Semiring.mul_zero] at h
      exact (by decide +kernel : (0:E) ≠ 1) h
    have := inverse hi
    grind only

private def intPower (z : E) : Int → E
  | .ofNat n => z^n
  | .negSucc n => (z^(n+1))⁻¹

instance : Pow E Int := ⟨intPower⟩

instance eisensteinField : Lean.Grind.Field E where
  div_eq_mul_inv := by intros; rfl
  zero_ne_one := by decide +kernel
  inv_zero := inv_zero
  mul_inv_cancel := inverse
  zpow_zero := by intro; rfl
  zpow_succ := by intros; rfl
  zpow_neg := by
    intro z n
    cases n with
    | ofNat n =>
      cases n with
      | zero =>
        change (1:E) = (1:E)⁻¹
        decide +kernel
      | succ n => rfl
    | negSucc n => exact (inverse_invol (z^(n+1))).symm

end E


/-! ## Three-component vectors and matrices -/

structure Vec (R : Type) where
  x : R
  y : R
  z : R
  deriving DecidableEq, Repr

structure Mat (R : Type) where
  u : Vec R
  v : Vec R
  w : Vec R
  deriving DecidableEq, Repr

variable {R : Type}

def Vec.map (f : R → R) (x : Vec R) : Vec R := ⟨f x.x, f x.y, f x.z⟩

def Mat.map (f : R → R) (M : Mat R) : Mat R := ⟨M.u.map f, M.v.map f, M.w.map f⟩

def Mat.transpose (M : Mat R) : Mat R :=
  ⟨⟨M.u.x, M.v.x, M.w.x⟩, ⟨M.u.y, M.v.y, M.w.y⟩, ⟨M.u.z, M.v.z, M.w.z⟩⟩

def Vec.dot [Add R] [Mul R] (x y : Vec R) := x.x*y.x + x.y*y.y + x.z*y.z

def Mat.apply [Add R] [Mul R] (M : Mat R) (x : Vec R) : Vec R :=
  ⟨M.u.dot x, M.v.dot x, M.w.dot x⟩

def Mat.mul [Add R] [Mul R] (M N : Mat R) : Mat R :=
  ⟨⟨M.u.dot N.transpose.u, M.u.dot N.transpose.v, M.u.dot N.transpose.w⟩,
   ⟨M.v.dot N.transpose.u, M.v.dot N.transpose.v, M.v.dot N.transpose.w⟩,
   ⟨M.w.dot N.transpose.u, M.w.dot N.transpose.v, M.w.dot N.transpose.w⟩⟩

def Mat.scale [Mul R] (a : R) (M : Mat R) : Mat R := M.map (a * ·)

def diag [OfNat R 0] (a b c : R) : Mat R := ⟨⟨a,0,0⟩, ⟨0,b,0⟩, ⟨0,0,c⟩⟩
def identity [OfNat R 0] [OfNat R 1] : Mat R := diag 1 1 1

private theorem vec_ext {x y : Vec R} (hx : x.x=y.x) (hy : x.y=y.y) (hz : x.z=y.z) :
    x = y := by cases x; cases y; simp_all

private theorem mat_ext {M N : Mat R} (hu : M.u=N.u) (hv : M.v=N.v) (hw : M.w=N.w) :
    M = N := by cases M; cases N; simp_all

section MatrixLaws
variable [Lean.Grind.CommRing R]

theorem Mat.mul_apply (M N : Mat R) (x : Vec R) :
    (M.mul N).apply x = M.apply (N.apply x) := by
  apply vec_ext <;> simp only [Mat.mul, Mat.transpose, Mat.apply, Vec.dot] <;> grind only

theorem Mat.assoc (M N P : Mat R) : (M.mul N).mul P = M.mul (N.mul P) := by
  apply mat_ext <;> apply vec_ext <;>
    simp only [Mat.mul, Mat.transpose, Vec.dot] <;> grind only

theorem Mat.identity_apply (x : Vec R) : identity.apply x = x := by
  apply vec_ext <;> simp only [identity, diag, Mat.apply, Vec.dot] <;> grind only

theorem Mat.identity_mul (M : Mat R) : identity.mul M = M := by
  apply mat_ext <;> apply vec_ext <;>
    simp only [identity, diag, Mat.mul, Mat.transpose, Vec.dot] <;> grind only

theorem Mat.transpose_dot (M : Mat R) (x y : Vec R) :
    (M.apply x).dot y = x.dot (M.transpose.apply y) := by
  simp only [Mat.apply, Vec.dot, Mat.transpose]
  grind only

end MatrixLaws

/-! ## Fortescue decomposition -/

open E

def star (M : Mat E) := M.transpose.map conj

/-- Synthesis from (zero, positive, negative) sequences to (a,b,c). -/
def T : Mat E :=
  ⟨⟨1,1,1⟩,⟨1,ω^2,ω⟩,⟨1,ω,ω^2⟩⟩

def Tinv := Mat.scale (1/3 : E) (star T)

def sequenceOf (x : Vec E) := Tinv.apply x
def phases (x : Vec E) := T.apply x

theorem fortescue_gram :
    (star T).mul T = diag 3 3 3 ∧ T.mul (star T) = diag 3 3 3 := by
  decide +kernel

theorem fortescue_inverse :
    T.mul (Mat.scale (1/3 : E) (star T)) = identity ∧
    (Mat.scale (1/3 : E) (star T)).mul T = identity := by
  decide +kernel

theorem phase_reconstruction (x : Vec E) : phases (sequenceOf x) = x := by
  unfold phases sequenceOf Tinv
  rw [← Mat.mul_apply,fortescue_inverse.1,Mat.identity_apply]

theorem sequence_reconstruction (x : Vec E) : sequenceOf (phases x) = x := by
  unfold phases sequenceOf Tinv
  rw [← Mat.mul_apply,fortescue_inverse.2,Mat.identity_apply]

def circulant (s m n : E) : Mat E := ⟨⟨s,m,n⟩,⟨n,s,m⟩,⟨m,n,s⟩⟩

def eigen (s m n : E) : Mat E :=
  diag (s+m+n) (s+ω^2*m+ω*n) (s+ω*m+ω^2*n)

theorem sequence_columns (s m n : E) :
    (circulant s m n).mul T = T.mul (eigen s m n) := by
  have := omega_cube
  apply mat_ext <;> apply vec_ext <;>
    simp only [Mat.mul, Mat.transpose, Vec.dot, circulant, eigen, T, diag] <;>
    grind only

theorem circulant_diagonal (s m n : E) :
    (Tinv.mul (circulant s m n)).mul T = eigen s m n := by
  rw [Mat.assoc, sequence_columns, ← Mat.assoc]
  unfold Tinv
  rw [fortescue_inverse.2,Mat.identity_mul]

/-- Balanced mutual impedances produce equal positive- and negative-sequence impedances. -/
theorem balanced_decoupling (s m : E) :
    (Tinv.mul (circulant s m m)).mul T = diag (s+2*m) (s-m) (s-m) := by
  rw [circulant_diagonal, eigen]
  have := omega_eq
  congr 1 <;> grind only

theorem sequence_network (s m : E) (i : Vec E) :
    sequenceOf ((circulant s m m).apply i) =
      (diag (s+2*m) (s-m) (s-m)).apply (sequenceOf i) := by
  have h : T.apply (sequenceOf i) = i := phase_reconstruction i
  rw [← balanced_decoupling, Mat.mul_apply, h, Mat.mul_apply]
  rfl


/-- The sesquilinear pairing V* I conjugates its first argument. -/
def power (v i : Vec E) : E := (v.map conj).dot i

theorem adjoint_power (M : Mat E) (v i : Vec E) :
    power (M.apply v) i = power v ((star M).apply i) := by
  simp only [power, Mat.apply, star, Mat.map, Mat.transpose, Vec.map, Vec.dot, conj_add, conj_mul]
  grind only

theorem synthesis_power (v i : Vec E) : power (phases v) (phases i) = 3*power v i := by
  rw [phases, phases, adjoint_power, ← Mat.mul_apply, fortescue_gram.1]
  simp only [power, diag, Mat.apply, Vec.dot]
  grind only

/-- For arbitrary unbalanced phases, total complex power is three times
the sum of the three sequence powers. -/
theorem fortescue_power (v i : Vec E) :
    power v i = 3*power (sequenceOf v) (sequenceOf i) := by
  rw [← synthesis_power, phase_reconstruction, phase_reconstruction]

def energy (v : Vec E) : Rat := v.x.norm + v.y.norm + v.z.norm

theorem self_power (v : Vec E) : power v v = scalar (energy v) := by
  simp only [power, Vec.dot, Vec.map, energy, scalar_add, ← mul_conj]
  grind only

theorem fortescue_energy (v : Vec E) : energy v = 3*energy (sequenceOf v) := by
  have h := fortescue_power v v
  rw [self_power, self_power] at h
  apply scalar_inj.mp
  rw [scalar_mul]
  exact h

/-! ## Clarke transform in rational α, β, zero coordinates -/

/-- Here β=(b-c)/3. Its physical amplitude-invariant counterpart is √3 β. -/
def clarke : Mat Rat :=
  ⟨⟨2/3,-1/3,-1/3⟩,⟨0,1/3,-1/3⟩,⟨1/3,1/3,1/3⟩⟩

def unclarke : Mat Rat :=
  ⟨⟨1,0,1⟩,⟨-1/2,3/2,1⟩,⟨-1/2,-3/2,1⟩⟩

def weights : Mat Rat := diag (3/2) (9/2) 3

theorem clarke_orthogonal :
    clarke.mul clarke.transpose = diag (2/3) (2/9) (1/3) := by
  decide +kernel

theorem clarke_inverse :
    clarke.mul unclarke = identity ∧ unclarke.mul clarke = identity ∧
    unclarke = clarke.transpose.mul weights := by
  decide +kernel

theorem clarke_reconstruction (x : Vec Rat) :
    unclarke.apply (clarke.apply x) = x ∧ clarke.apply (unclarke.apply x) = x := by
  rw [← Mat.mul_apply, ← Mat.mul_apply, clarke_inverse.1, clarke_inverse.2.1,
    Mat.identity_apply]
  exact ⟨rfl,rfl⟩

theorem clarke_weighted_gram : (clarke.transpose.mul weights).mul clarke = identity := by
  rw [← clarke_inverse.2.2,clarke_inverse.2.1]

def weightedPower (v i : Vec Rat) := 3/2*v.x*i.x + 9/2*v.y*i.y + 3*v.z*i.z

theorem clarke_power (v i : Vec Rat) :
    v.dot i = weightedPower (clarke.apply v) (clarke.apply i) := by
  have form (x y : Vec Rat) : weightedPower x y = x.dot (weights.apply y) := by
    simp only [weightedPower, weights, Mat.apply, diag, Vec.dot]
    grind only
  rw [form, Mat.transpose_dot, ← Mat.mul_apply, ← Mat.mul_apply,
    clarke_weighted_gram, Mat.identity_apply]


def realPhases (x : Vec Rat) : Vec E := ⟨scalar x.x,scalar x.y,scalar x.z⟩

/-- A real triple has conjugate positive and negative sequences.
From Clarke coordinates the positive component is (α+β)/2 + βω. -/
def toSequences (u : Vec Rat) : Vec E :=
  let pos : E := ⟨(u.x+u.y)/2,u.y⟩
  ⟨scalar u.z, pos, conj pos⟩

theorem clarke_fortescue (x : Vec Rat) :
    sequenceOf (realPhases x) = toSequences (clarke.apply x) := by
  let t := scalar (1/3)
  let a : E := ⟨0,1/3⟩
  let b : E := ⟨-1/3,-1/3⟩
  have ht : Tinv = ⟨⟨t,t,t⟩,⟨t,a,b⟩,⟨t,b,a⟩⟩ := by
    unfold t a b
    decide +kernel
  have h2 := Rat.mul_inv_cancel 2 (by decide)
  rw [sequenceOf,ht]
  apply vec_ext <;> apply E.coord <;>
    simp only [t, a, b, clarke, Mat.apply, Vec.dot, realPhases, toSequences, E.add_a, E.add_b,
      E.mul_a, E.mul_b, E.conj, scalar, Rat.div_def] <;> grind only


#print axioms E.eisensteinRing
#print axioms E.eisensteinField
#print axioms E.scalar_inj
#print axioms E.scalar_add
#print axioms E.scalar_mul
#print axioms E.basis
#print axioms E.omega_eq
#print axioms E.omega_cube
#print axioms E.omega_ne_one
#print axioms E.conj_omega
#print axioms E.conj_scalar
#print axioms E.conj_invol
#print axioms E.conj_add
#print axioms E.conj_mul
#print axioms E.norm_conj
#print axioms E.mul_conj
#print axioms E.norm_mul
#print axioms E.norm_doubled
#print axioms E.norm_nonneg
#print axioms E.norm_eq_zero
#print axioms E.norm_pos
#print axioms E.inv_zero
#print axioms E.inverse
#print axioms E.inverse_invol
#print axioms Mat.mul_apply
#print axioms Mat.assoc
#print axioms Mat.identity_apply
#print axioms Mat.identity_mul
#print axioms Mat.transpose_dot
#print axioms fortescue_gram
#print axioms fortescue_inverse
#print axioms phase_reconstruction
#print axioms sequence_reconstruction
#print axioms sequence_columns
#print axioms circulant_diagonal
#print axioms balanced_decoupling
#print axioms sequence_network
#print axioms adjoint_power
#print axioms synthesis_power
#print axioms fortescue_power
#print axioms self_power
#print axioms fortescue_energy
#print axioms clarke_orthogonal
#print axioms clarke_inverse
#print axioms clarke_reconstruction
#print axioms clarke_weighted_gram
#print axioms clarke_power
#print axioms clarke_fortescue

end ThreePhase

