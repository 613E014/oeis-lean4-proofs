import Std

/-!
# The two finite sums conjectured for OEIS A265649

The first sum is a binomial transform after shifting the index by k.
The second pairs the reverse Bessel triangle with Laguerre coefficients.
Both transforms have short row recurrences proved by finite telescoping.

The index j of A001497 runs in order of *decreasing* Bessel powers.
For instance its second row is 3,3,1. See https://oeis.org/A001497 and
https://oeis.org/A021009 for the two coefficient conventions.
-/
namespace PolyTriangleA265649

set_option maxHeartbeats 1000000

/-- A265649 with a zero left neighbor at column zero. -/
def T : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | n+1, 0 => (2*n+1) * T n 0
  | n+1, k+1 => T n k + (2*n+1+(k+1)) * T n (k+1)

theorem above {n k : Nat} (h : n < k) : T n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [T, ih (k := k) (by omega), ih (k := k+1) (by omega), Nat.mul_zero]

/-- Binomial coefficients in the rational field, by Pascal's recurrence. -/
def C : Nat → Nat → Rat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => C n k + C n (k+1)

def fact : Nat → Rat
  | 0 => 1
  | n+1 => (n+1 : Rat) * fact n

/-- Half-open sum of f at indices 0 through n-1. -/
def sum : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n+1, f => sum n f + f n

private theorem cancel {x y z : Rat} (hz : z ≠ 0) (h : x * z = y * z) : x = y := by
  rw [← Rat.mul_div_cancel (a := x) hz, h, Rat.mul_div_cancel hz]

private theorem succ_ne (n : Nat) : (n : Rat)+1 ≠ 0 := by
  have h : ((n+1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega))
  simpa using h

private theorem fact_ne (n : Nat) : fact n ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih => simp [fact, Rat.mul_eq_zero, ih, succ_ne]

private theorem Czero (n : Nat) : C n 0 = 1 := by cases n <;> rfl

private theorem C_above {n k : Nat} (h : n < k) : C n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [C, ih (k := k) (by omega), ih (k := k+1) (by omega), Rat.add_zero]

private theorem choose_up (n k : Nat) :
    ((k : Rat)+1) * C (n+1) (k+1) = ((n : Rat)+1) * C n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [C, Rat.add_zero]
    | succ => simp [C, Rat.add_zero]
  | succ n ih =>
    rw [C]
    cases k with
    | zero =>
      have h := ih 0
      rw [Czero] at h
      rw [Czero]
      grind
    | succ k =>
      have h := ih k
      have g := ih (k+1)
      rw [C.eq_4 n k]
      rw [C.eq_4 n k] at h
      grind

private theorem choose_flat (n k : Nat) :
    ((n : Rat)+1-k) * C (n+1) k = ((n : Rat)+1) * C n k := by
  cases k with
  | zero => rw [Czero, Czero]; grind
  | succ k =>
    have h := choose_up n k
    rw [C] at h ⊢
    grind

theorem choose_factorial (k t : Nat) : C (k+t) k * fact k * fact t = fact (k+t) := by
  induction k with
  | zero => simp [Czero, fact]
  | succ k ih =>
    rw [show k+1+t = k+t+1 by omega, fact.eq_2 k, fact.eq_2 (k+t)]
    have h := choose_up (k+t) k
    calc
      _ = (((k : Rat)+1) * C (k+t+1) (k+1)) * (fact k * fact t) := by grind
      _ = _ := by rw [h, ← ih]; grind

/- A bidiagonal row update and its action on two columns of a kernel.
   The partial sum has one boundary term, zero at the final step. -/
private theorem row_map (n : Nat) (f g c d u v : Nat → Rat) (a b : Rat)
    (top : f (n+1) = 0) (init : g 0 = d 0 * f 0)
    (step : ∀ i, g (i+1) = c i * f i + d (i+1) * f (i+1))
    (act : ∀ i, c i * u (i+1) + d i * u i = a * u i + b * v i) :
    sum (n+2) (fun i => g i * u i) =
      a * sum (n+1) (fun i => f i * u i) + b * sum (n+1) (fun i => f i * v i) := by
  have part (m : Nat) :
      sum (m+1) (fun i => g i * u i) =
        a * sum m (fun i => f i * u i) + b * sum m (fun i => f i * v i) +
          d m * f m * u m := by
    induction m with
    | zero => simp [sum, init, Rat.zero_add]
    | succ m ih =>
      rw [sum, ih, sum, sum, step]
      have h := congrArg (fun z => f m * z) (act m)
      grind
  rw [part, top, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]

/-! ## First conjecture -/

/-- Column k of the kernel, extended by zeros up to row k. -/
private def F (k r : Nat) : Rat :=
  if k ≤ r then (-1/4 : Rat)^(r-k) * C (2*(r-k)+k) (r-k) else 0

private theorem F_at (k j : Nat) :
    F k (k+j) = (-1/4 : Rat)^j * C (2*j+k) j := by
  simp [F]

private theorem F_diag (k : Nat) : F k k = 1 := by simp [F, Czero]

private theorem shift_neg (j : Nat) :
    (-1/4 : Rat)^j = -4 * (-1/4 : Rat)^(j+1) := by
  rw [Rat.pow_succ, Rat.mul_comm (_ ^ _), ← Rat.mul_assoc,
    show (-4 : Rat) * (-1/4) = 1 by decide +kernel, Rat.one_mul]

private theorem F_right (k r : Nat) :
    ((r : Rat)+1) * F (k+1) (r+1) = (2*r+1-(k : Rat)) * F k r := by
  by_cases hk : k ≤ r
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show k+j+1 = k+1+j by omega, F_at, F_at, ← Nat.add_assoc]
    have h := choose_flat (2*j+k) j
    have w := congrArg (fun z => (-1/4 : Rat)^j * z) h
    grind
  · simp [F, hk]

private theorem F_vertical (k r : Nat) :
    (2*(r : Rat)-k) * F (k+1) r = -4 * ((r : Rat)-k) * F k r := by
  by_cases hk : k+1 ≤ r
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [F_at, show k+1+j = k+(j+1) by omega, F_at,
      show 2*(j+1)+k = 2*j+(k+1)+1 by omega, shift_neg j]
    have w := congrArg (fun z => (-1/4 : Rat)^(j+1) * z) (choose_up (2*j+(k+1)) j)
    grind
  · by_cases e : k = r
    · subst r; simp [F, Rat.sub_self, hk]
    · simp [F, hk, show ¬ k ≤ r by omega]

private theorem F_first (r : Nat) :
    2*((r : Rat)+1) * F 0 (r+1) + (2*(r : Rat)+1) * F 0 r = 0 := by
  have d : C (2*r+2) (r+1) = 2 * C (2*r+1) r := by
    apply cancel (succ_ne r)
    have h := choose_up (2*r+1) r
    grind
  simp only [F, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
  rw [show 2*(r+1) = 2*r+2 by omega, d, shift_neg r]
  have h := congrArg (fun z => (-1/4 : Rat)^(r+1) * z) (choose_flat (2*r) r)
  grind

private theorem F_relation (k r : Nat) :
    2*((r : Rat)+1) * F k (r+1) + (2*(r : Rat)+1-k) * F k r =
      2*k * F (k-1) r := by
  cases k with
  | zero => have h := F_first r; grind
  | succ k =>
    rw [Nat.succ_sub_one]
    have h := F_right k r
    have g := F_vertical k r
    grind

private theorem sum_scale (z : Rat) (f : Nat → Rat) (n : Nat) :
    z * sum n f = sum n (fun i => z * f i) := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum, sum, Rat.mul_add, ih]

private theorem sum_eq (n : Nat) (f g : Nat → Rat) (h : ∀ i, f i = g i) :
    sum n f = sum n g := by rw [funext h]

private def S (n k : Nat) : Rat := sum (n+1) (fun i => C n i * F k i)

private theorem S_step (n k : Nat) :
    2*((n : Rat)+1)*S (n+1) k =
      (2*(n : Rat)+1+k)*S n k + 2*k*S n (k-1) := by
  unfold S
  rw [sum_scale]
  let g (i : Nat) := 2*((n : Rat)+1)*C (n+1) i
  let c (i : Nat) := 2*((i : Rat)+1)
  let d (i : Nat) := 2*((n : Rat)+1+i)
  have e : ∀ i, g (i+1) = c i * C n i + d (i+1) * C n (i+1) := by
    intro i
    have h := choose_up n i
    rw [C] at h
    unfold g c d
    rw [C.eq_4]
    grind
  have t : ∀ i, c i * F k (i+1) + d i * F k i =
      (2*(n : Rat)+1+k) * F k i + 2*k*F (k-1) i := by
    intro i
    unfold c d
    have h := F_relation k i
    grind
  rw [← row_map n (C n) g c d (F k) (F (k-1)) _ _
    (C_above (by omega)) (by unfold g d; rw [Czero, Czero]; grind) e t]
  apply sum_eq
  intro i
  unfold g
  grind

private theorem S_value (n k : Nat) :
    (2 : Rat)^n * fact n * S n k = (2 : Rat)^k * fact k * T n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [S, sum, F_diag, T, Czero, fact, Rat.zero_add]
    | succ k => simp [S, sum, F, T, Rat.zero_add]
  | succ n ih =>
    calc
      _ = (2 : Rat)^n * fact n * (2*((n : Rat)+1)*S (n+1) k) := by
        rw [Rat.pow_succ, fact.eq_2 n]
        grind
      _ = (2*(n : Rat)+1+k) * ((2 : Rat)^k * fact k * T n k) +
          2*k * ((2 : Rat)^(k-1) * fact (k-1) * T n (k-1)) := by
        rw [S_step, ← ih k, ← ih (k-1)]
        grind
      _ = _ := by
        cases k with
        | zero => rw [T.eq_3]; grind
        | succ k => rw [T.eq_4, Nat.succ_sub_one, Rat.pow_succ, fact.eq_2 k]; grind

private theorem shift_sum (k m : Nat) (f : Nat → Rat) (h : ∀ i, i < k → f i = 0) :
    sum (k+m) f = sum m (fun j => f (k+j)) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, sum]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [sum, h k (by omega), ih (fun i hi => h i (by omega)), Rat.add_zero]
  | succ m ih => rw [← Nat.add_assoc, sum, ih, sum]

private theorem S_formula (k t : Nat) :
    S (k+t) k = sum (t+1) (fun j =>
      (-1/4 : Rat)^j * C (2*j+k) j * C (k+t) (j+k)) := by
  unfold S
  rw [Nat.add_assoc, shift_sum k (t+1) _ (by
    intro i hi
    simp [F, show ¬ k ≤ i by omega])]
  apply sum_eq
  intro j
  rw [F_at, Nat.add_comm j k, Rat.mul_comm]

private theorem pow_split (k t : Nat) : (2 : Rat)^(k+t) = 2^k * 2^t := by
  induction t with
  | zero => simp
  | succ t ih => rw [← Nat.add_assoc, Rat.pow_succ, ih, Rat.pow_succ, Rat.mul_assoc]

/-- First conjecture in the saved A265649 entry. The identity continues
to hold above the diagonal under truncated natural subtraction. -/
theorem conjecture_one (n k : Nat) :
    (T n k : Rat) = 2^(n-k) * fact (n-k) * C n k *
      sum (n-k+1) (fun j => (-1/4 : Rat)^j * C (2*j+k) j * C n (j+k)) := by
  by_cases h : k ≤ n
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, ← S_formula]
    have nz : (2 : Rat)^k * fact k ≠ 0 := by
      have hp : (2 : Rat)^k ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
      simp [Rat.mul_eq_zero, hp, fact_ne]
    apply cancel nz
    rw [Rat.mul_comm (T _ _ : Rat), ← S_value, pow_split, ← choose_factorial]
    grind
  · rw [above (by omega), C_above (by omega)]
    simp

/-! ## Second conjecture -/

/-- Bessel coefficient of the p-th power, in ascending power order. -/
def bessel (m p : Nat) : Rat :=
  if p ≤ m then fact (m+p) / (2^p * fact p * fact (m-p)) else 0

/-- A001497 uses powers m, m-1, ..., 0 in each row. -/
def A001497 (m j : Nat) : Rat := if j ≤ m then bessel m (m-j) else 0

/-- A021009 is signed by column. -/
def A021009 (r k : Nat) : Rat := (-1)^k * (fact r / fact k) * C r k

theorem bessel_order (m j : Nat) (h : j ≤ m) :
    A001497 m j = fact (2*m-j) / (2^(m-j)*fact (m-j)*fact j) := by
  simp only [A001497, h, ↓reduceIte, bessel, Nat.sub_le]
  rw [show m+(m-j) = 2*m-j by omega, show m-(m-j) = j by omega]

private def D (j t : Nat) : Rat := 2^t * fact t * fact j

private theorem D_ne (j t : Nat) : D j t ≠ 0 := by
  have hp : (2 : Rat)^t ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
  simp [D, Rat.mul_eq_zero, hp, fact_ne]

private theorem D_row (j t : Nat) : D j (t+1) = 2*((t : Rat)+1) * D j t := by
  unfold D
  rw [Rat.pow_succ, fact.eq_2 t]
  grind

private theorem D_col (j t : Nat) : D (j+1) t = ((j : Rat)+1) * D j t := by
  unfold D
  rw [fact.eq_2 j]
  grind

private theorem bessel_den (j t : Nat) :
    A001497 (j+t) j * D j t = fact (j+2*t) := by
  rw [bessel_order _ _ (by omega), Nat.add_sub_cancel_left,
    show 2*(j+t)-j = j+2*t by omega]
  exact Rat.div_mul_cancel (D_ne j t)

private theorem bessel_initial (m : Nat) :
    A001497 (m+1) 0 = (2*(m : Rat)+1)*A001497 m 0 := by
  apply cancel (D_ne 0 (m+1))
  have h := bessel_den 0 (m+1)
  have e := bessel_den 0 m
  simp only [Nat.zero_add] at h e
  rw [h, show 2*(m+1) = 2*m+1+1 by omega, fact.eq_2 (2*m+1), fact.eq_2 (2*m),
    ← e, D_row]
  grind

private theorem bessel_aux (j t : Nat) :
    ((j : Rat)+2*t) * A001497 (j+t) (j+1) * D (j+1) t = 2*t * fact (j+2*t) := by
  cases t with
  | zero =>
    have h : A001497 (j+0) (j+1) = 0 := by
      simp [A001497, show ¬ j+1 ≤ j by omega]
    rw [h]
    grind
  | succ t =>
    rw [show j+(t+1) = j+1+t by omega, D_row,
      show j+2*(t+1) = j+1+2*t+1 by omega, fact.eq_2 (j+1+2*t), ← bessel_den (j+1) t]
    grind

private theorem bessel_step (m j : Nat) :
    A001497 (m+1) (j+1) =
      1 * A001497 m j + (2*(m : Rat)+1-↑(j+1)) * A001497 m (j+1) := by
  by_cases h : j ≤ m
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    apply cancel (D_ne (j+1) t)
    rw [show j+t+1 = j+1+t by omega, bessel_den,
      show j+1+2*t = j+2*t+1 by omega, fact.eq_2 (j+2*t), Rat.add_mul,
      D_col, ← bessel_den j t]
    have e := bessel_aux j t
    rw [D_col, ← bessel_den j t] at e
    grind
  · simp [A001497, h, show ¬ j+1 ≤ m by omega, Rat.add_zero]

/-- k! times the unsigned Laguerre coefficient of degree k in row r. -/
private def L (k r : Nat) : Rat := fact r * C r k

private theorem laguerre_step (r k : Nat) :
    L k (r+1) = ((r : Rat)+1+k) * L k r + k * L (k-1) r := by
  unfold L
  rw [fact.eq_2 r]
  cases k with
  | zero => rw [Czero, Czero]; grind
  | succ k =>
    rw [Nat.succ_sub_one, C.eq_4]
    have h := congrArg (fun z => fact r * z) (choose_up r k)
    rw [C.eq_4] at h
    grind

private def U (m k : Nat) : Rat :=
  sum (m+1) (fun j => A001497 m j * L k (j+1))

private theorem U_step (m k : Nat) :
    U (m+1) k = (2*((m : Rat)+1)+1+k)*U m k + k*U m (k-1) := by
  let d (j : Nat) := 2*(m : Rat)+1-j
  have top : A001497 m (m+1) = 0 := by simp [A001497, show ¬ m+1 ≤ m by omega]
  have init : A001497 (m+1) 0 = d 0 * A001497 m 0 := by
    unfold d
    rw [bessel_initial]
    grind
  refine row_map m (A001497 m) (A001497 (m+1)) (fun _ => 1) d
    (fun j => L k (j+1)) (fun j => L (k-1) (j+1))
    (2*((m : Rat)+1)+1+k) k top init (bessel_step m) ?_
  intro j
  unfold d
  rw [laguerre_step (j+1) k]
  grind

private theorem U_value (m k : Nat) : U m k = fact k * T (m+1) k := by
  induction m generalizing k with
  | zero =>
    have b : A001497 0 0 = 1 := by decide +kernel
    cases k with
    | zero => simp [U, sum, b, L, fact, Czero, T, Rat.zero_add]
    | succ k =>
      cases k with
      | zero => simp [U, sum, b, L, fact, C, T, Rat.zero_add, Rat.add_zero]
      | succ k => simp [U, sum, b, L, C_above (n := 1) (k := k+2) (by omega),
          above (n := 1) (k := k+2) (by omega), Rat.add_zero]
  | succ m ih =>
    rw [U_step, ih k, ih (k-1)]
    cases k with
    | zero => rw [T.eq_3 (m+1)]; grind
    | succ k => rw [T.eq_4 (m+1), Nat.succ_sub_one, fact.eq_2 k]; grind

private theorem sign_square (k : Nat) : (-1 : Rat)^k * (-1)^k = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Rat.pow_succ]; grind

/-- Second conjecture in the saved A265649 entry, including columns above n. -/
theorem conjecture_two (n k : Nat) (h : 1 ≤ n) :
    (T n k : Rat) = (-1 : Rat)^k *
      sum n (fun j => A001497 (n-1) j * A021009 (j+1) k) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [Nat.succ_sub_one]
    apply cancel (fact_ne k)
    rw [Rat.mul_comm (T _ _ : Rat), ← U_value, Rat.mul_comm _ (fact k),
      ← Rat.mul_assoc, sum_scale]
    unfold U
    apply sum_eq
    intro j
    unfold A021009 L
    have e := sign_square k
    have f := Rat.div_mul_cancel (a := fact (j+1)) (fact_ne k)
    calc
      _ = A001497 m j * (((-1 : Rat)^k * (-1)^k) *
          (fact (j+1) / fact k * fact k) * C (j+1) k) := by rw [e, f, Rat.one_mul]
      _ = _ := by grind

/-- The ascending-power convention in the brief gives a different sum. -/
theorem ascending_order_counterexample :
    (T 3 0 : Rat) = 15 ∧
    (-1 : Rat)^0 * sum 3 (fun j => bessel 2 j * A021009 (j+1) 0) = 25 := by
  decide +kernel

#print axioms above
#print axioms choose_factorial
#print axioms conjecture_one
#print axioms bessel_order
#print axioms conjecture_two
#print axioms ascending_order_counterexample

end PolyTriangleA265649
