import Std

/-!
# OEIS A323689

The coefficient of t^r in (i+t)^m/(1+it)^(m+1) is i^(m-r) D(m,r),
where D is the Delannoy array.  Symmetry pairs conjugate contributions
in every positive degree after t = x^m, and the diagonal is odd.
The constant term of the full series is prescribed separately by OEIS.
-/

namespace GaussianGf

/-! ## Formal series over the Gaussian integers -/

abbrev G := Int × Int
abbrev Series := Nat → G

def one : Series
  | 0 => (1, 0)
  | _ + 1 => (0, 0)

/-- Multiplication by 1 + it. -/
def den (f : Series) : Series
  | 0 => f 0
  | k + 1 => ((f (k+1)).1 - (f k).2, (f (k+1)).2 + (f k).1)

/-- Multiplication by i + t. -/
def num (f : Series) : Series
  | 0 => (-(f 0).2, (f 0).1)
  | k + 1 => (-(f (k+1)).2 + (f k).1, (f (k+1)).1 + (f k).2)

/-- Formal division by 1 + it, coefficient by coefficient. -/
def divDen (f : Series) : Nat → G
  | 0 => f 0
  | k + 1 => ((f (k+1)).1 + (divDen f k).2, (f (k+1)).2 - (divDen f k).1)

private theorem den_div (f : Series) : den (divDen f) = f := by
  funext k
  cases k with
  | zero => rfl
  | succ k => simp [den, divDen]

private theorem div_den (f : Series) : divDen (den f) = f := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => rw [divDen, ih, den]; simp

private theorem den_num (f : Series) : den (num f) = num (den f) := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    cases k <;> simp only [den, num, Prod.mk.injEq] <;> omega

def iter (a : Series → Series) : Nat → Series → Series
  | 0, f => f
  | k+1, f => iter a k (a f)

private theorem iter_step (a : Series → Series) (k : Nat) (f : Series) :
    iter a (k+1) f = a (iter a k f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => exact ih (a f)

private theorem iter_cancel (a b : Series → Series) (h : ∀ f, a (b f) = f)
    (k : Nat) (f : Series) : iter a k (iter b k f) = f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_step b, iter, h, ih]

private theorem iter_den_num (k : Nat) (f : Series) :
    iter den k (num f) = num (iter den k f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [iter, den_num, ih, iter]

/-- The summand as a series in t before substituting t = x^m. -/
def gf (m : Nat) : Series := iter divDen (m+1) (iter num m one)

theorem gf_rational (m : Nat) : iter den (m+1) (gf m) = iter num m one :=
  iter_cancel den divDen den_div _ _

theorem gf_unique (m : Nat) (f : Series) (h : iter den (m+1) f = iter num m one) :
    f = gf m := by
  unfold gf
  rw [← h, iter_cancel divDen den div_den]

/-! ## Delannoy coefficients -/

def D : Nat → Nat → Int
  | 0, _ => 1
  | _+1, 0 => 1
  | m+1, r+1 => D m (r+1) + D m r + D (m+1) r

theorem D_symm (m r : Nat) : D m r = D r m := by
  induction m generalizing r with
  | zero => cases r <;> simp [D]
  | succ m ih =>
    induction r with
    | zero => rw [D, D]
    | succ r ihr =>
      rw [D.eq_3 m r, D.eq_3 r m, ih (r+1), ih r, ihr]
      omega

theorem D_pos_odd (m r : Nat) : 0 < D m r ∧ D m r % 2 = 1 := by
  induction m generalizing r with
  | zero => rw [D]; decide
  | succ m ih =>
    induction r with
    | zero => rw [D]; decide
    | succ r ihr =>
      have := ih r
      have := ih (r+1)
      rw [D]
      omega

theorem D_one (r : Nat) : D 1 r = 2 * (r : Int) + 1 := by
  induction r with
  | zero => rw [D]; decide
  | succ r ih => rw [D, D, D, ih]; omega

/-- i^k times the integer z. -/
def phase (k : Nat) (z : Int) : G :=
  if k % 4 = 0 then (z, 0)
  else if k % 4 = 1 then (0, z)
  else if k % 4 = 2 then (-z, 0)
  else (0, -z)

private theorem turn (k : Nat) (z : Int) :
    phase (k+1) z = (-(phase k z).2, (phase k z).1) := by
  unfold phase
  repeat' split
  all_goals simp <;> omega

private theorem period (k : Nat) (z : Int) : phase (k+4) z = phase k z := by
  simp [phase]

private theorem phase_add (k : Nat) (x y z : Int) :
    phase k (x+y+z) = ((phase k x).1 + (phase k y).1 + (phase k z).1,
      (phase k x).2 + (phase k y).2 + (phase k z).2) := by
  unfold phase
  repeat' split
  all_goals simp <;> omega

/-- The exponent m + 3r is congruent to m - r modulo 4. -/
def term (m r : Nat) : G := phase (m + 3*r) (D m r)

private theorem back (k : Nat) (z : Int) :
    phase (k+3) z = ((phase k z).2, -(phase k z).1) := by
  have h := turn (k+3) z
  rw [show k+3+1 = k+4 by rfl, period] at h
  have u := congrArg Prod.fst h
  have v := congrArg Prod.snd h
  exact Prod.ext v.symm (by dsimp at u; omega)

private theorem den_term_zero : den (term 0) = one := by
  funext r
  cases r with
  | zero => simp [den, term, D, phase, one]
  | succ r =>
    rw [den, one]
    simp only [term, D, Nat.zero_add]
    rw [show 3*(r+1) = 3*r+3 by omega, back]
    simp
    omega

private theorem den_term_succ (m : Nat) : den (term (m+1)) = num (term m) := by
  funext r
  cases r with
  | zero =>
    have h0 : D m 0 = 1 := by cases m <;> rw [D]
    rw [den, num]
    simp only [term, Nat.mul_zero, Nat.add_zero, h0]
    rw [D, turn]
  | succ r =>
    rw [den, num]
    unfold term
    rw [show m+1+3*(r+1) = m+3*r+4 by omega, period,
      show m+1+3*r = m+3*r+1 by omega, turn,
      show m+3*(r+1) = m+3*r+3 by omega, back, D.eq_3 m r, phase_add]
    simp only [Prod.mk.injEq]
    omega

/-- Exact coefficient of the rational summand. -/
theorem gf_coeff (m r : Nat) : gf m r = phase (m + 3*r) (D m r) := by
  have e : iter den (m+1) (term m) = iter num m one := by
    induction m with
    | zero => exact den_term_zero
    | succ m ih => rw [iter, den_term_succ, iter_den_num, ih, iter_step num]
  exact congrFun (gf_unique m (term m) e).symm r

theorem gf_conj (m r : Nat) : gf r m = ((gf m r).1, -(gf m r).2) := by
  rw [gf_coeff, gf_coeff, D_symm r m]
  unfold phase
  repeat' split
  all_goals simp <;> omega

theorem gf_diag (m : Nat) : gf m m = (D m m, 0) := by
  rw [gf_coeff]
  have h : (m + 3*m) % 4 = 0 := by omega
  simp [phase, h]

private theorem mod_four (m : Nat) :
    m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega

private theorem phase_residues (m r : Nat) :
    (m*r % 4 = 1 → (m+3*r) % 4 = 0) ∧
    (m*r % 4 = 2 → (m+3*r) % 4 = 1 ∨ (m+3*r) % 4 = 3) ∧
    (m*r % 4 = 3 → (m+3*r) % 4 = 2) := by
  rw [Nat.mul_mod]
  rcases mod_four m with h|h|h|h <;> rcases mod_four r with g|g|g|g <;>
    rw [h, g] <;> omega

theorem gf_residues (m r : Nat) :
    (m*r % 4 = 1 → (gf m r).1 = D m r) ∧
    (m*r % 4 = 2 → (gf m r).1 = 0) ∧
    (m*r % 4 = 3 → (gf m r).1 = -D m r) := by
  obtain ⟨h₁, h₂, h₃⟩ := phase_residues m r
  rw [gf_coeff]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp [phase, h₁ h]
  · rcases h₂ h with e|e <;> simp [phase, e]
  · simp [phase, h₃ h]

/-! ## Finite coefficient extraction -/

/-- Sum over the positive integers from 1 to n inclusive. -/
def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => total n f + f (n+1)

private theorem total_add (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih]; omega

private theorem total_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ i, 0 < i → i ≤ n → f i = g i) : total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun i hi li => h i hi (by omega)), h (n+1) (by omega) (by omega)]

private theorem total_zero {n : Nat} {f : Nat → Int}
    (h : ∀ i, 0 < i → i ≤ n → f i = 0) : total n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, ih (fun i hi li => h i hi (by omega)), h (n+1) (by omega) (by omega)]
    rfl

private theorem total_single {n q : Nat} {f : Nat → Int} (hq : 0 < q) (lq : q ≤ n)
    (h : ∀ i, 0 < i → i ≤ n → i ≠ q → f i = 0) : total n f = f q := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases e : q = n+1
    · rw [total_zero (fun i hi li => h i hi (by omega) (by omega)), e, Int.zero_add]
    · rw [ih (by omega) (fun i hi li => h i hi (by omega)),
        h (n+1) (by omega) (by omega) (by omega), Int.add_zero]

/-- For m > 0 this is [x^N] of the m-th summand after t = x^m. -/
def substCoeff (N m : Nat) : G :=
  if m ∣ N then gf m (N/m) else (0, 0)

def partialSum (N b : Nat) : G :=
  (total b (fun m => (substCoeff N m).1), total b (fun m => (substCoeff N m).2))

/-- The positive-degree coefficient stabilizes once b reaches N. -/
theorem partial_stable {N b : Nat} (h : 0 < N) (l : N ≤ b) :
    partialSum N b = partialSum N N := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases e : N = b+1
    · rw [e]
    · have nd : ¬ b+1 ∣ N := fun d => by have := Nat.le_of_dvd h d; omega
      rw [← ih (by omega)]
      simp [partialSum, total, substCoeff, nd]

/-- A323689 as a Gaussian coefficient, with the specified constant term 1. -/
def coeff (N : Nat) : G := if N = 0 then (1, 0) else partialSum N N

/-- Integer part. The theorem `real_integer` identifies this with the full coefficient. -/
def a (N : Nat) : Int := (coeff N).1

def entry (N m r : Nat) : G := if m*r = N then gf m r else (0, 0)

def squareSum (b : Nat) (f : Nat → Nat → Int) : Int :=
  total b (fun m => total b (f m))

private theorem row {N m : Nat} (hn : 0 < N) (hm : 0 < m)
    (proj : G → Int) (hz : proj (0, 0) = 0) :
    total N (fun r => proj (entry N m r)) = proj (substCoeff N m) := by
  unfold substCoeff
  split
  next h =>
    have mul : m * (N/m) = N := Nat.mul_div_cancel' h
    have pos : 0 < N/m := Nat.div_pos (Nat.le_of_dvd hn h) hm
    rw [total_single pos (Nat.div_le_self N m) (by
      intro i _ _ ne
      have no : m*i ≠ N := fun he => ne (Nat.eq_of_mul_eq_mul_left hm (he.trans mul.symm))
      simp [entry, no, hz])]
    simp [entry, mul]
  next h =>
    rw [hz]
    apply total_zero
    intro i _ _
    have no : m*i ≠ N := fun he => h ⟨i, he.symm⟩
    simp [entry, no, hz]

/-- Sum over all ordered positive factor pairs, without assuming reality. -/
theorem coeff_pairs {N : Nat} (hn : 0 < N) :
    coeff N = (squareSum N (fun m r => (entry N m r).1),
      squareSum N (fun m r => (entry N m r).2)) := by
  rw [coeff, ite_eq_right (by omega)]
  exact Prod.ext (total_congr (fun _ hm _ => (row hn hm Prod.fst rfl).symm))
    (total_congr (fun _ hm _ => (row hn hm Prod.snd rfl).symm))

private theorem square_step (n : Nat) (f : Nat → Nat → Int) :
    squareSum (n+1) f = squareSum n f +
      total n (fun i => f i (n+1) + f (n+1) i) + f (n+1) (n+1) := by
  simp only [squareSum, total, total_add]
  omega

/-! ## Pairing and the square criterion -/

private theorem entry_conj (N m r : Nat) :
    entry N r m = ((entry N m r).1, -(entry N m r).2) := by
  unfold entry
  rw [Nat.mul_comm r m]
  split
  · exact gf_conj m r
  · rfl

private theorem im_zero (N b : Nat) :
    squareSum b (fun m r => (entry N m r).2) = 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [square_step, ih]
    have diag := congrArg Prod.snd (entry_conj N (b+1) (b+1))
    dsimp at diag
    rw [total_zero (by
      intro i _ _
      rw [entry_conj N i (b+1)]
      dsimp
      omega)]
    omega

/-- All coefficients with the OEIS constant-term convention lie in ℤ. -/
theorem real_integer (N : Nat) : coeff N = (a N, 0) := by
  unfold a
  by_cases h : N = 0
  · simp [coeff, h]
  · rw [coeff_pairs (by omega : 0 < N), im_zero]

private theorem re_parity (N b : Nat) :
    squareSum b (fun m r => (entry N m r).1) % 2 = 1 ↔
    ∃ k, 0 < k ∧ k ≤ b ∧ N = k*k := by
  induction b with
  | zero =>
    simp [squareSum, total]
    intro x hx
    omega
  | succ b ih =>
    rw [square_step, total_add]
    have same : total b (fun i => (entry N (b+1) i).1) =
        total b (fun i => (entry N i (b+1)).1) :=
      total_congr (fun i _ _ => by rw [entry_conj N i (b+1)])
    rw [same]
    by_cases e : (b+1)*(b+1) = N
    · have odd : (entry N (b+1) (b+1)).1 % 2 = 1 := by
        simp [entry, e, gf_diag, (D_pos_odd (b+1) (b+1)).2]
      have no : ¬ ∃ k, 0 < k ∧ k ≤ b ∧ N = k*k := by
        rintro ⟨k, _, hk, eq⟩
        have := Nat.mul_self_lt_mul_self (by omega : k < b+1)
        omega
      have ev := mt ih.mp no
      exact iff_of_true (by omega) ⟨b+1, by omega, by omega, e.symm⟩
    · have diag : (entry N (b+1) (b+1)).1 = 0 := by simp [entry, e]
      constructor
      · intro h
        obtain ⟨k, hk, lk, he⟩ := ih.mp (by omega)
        exact ⟨k, hk, by omega, he⟩
      · rintro ⟨k, hk, lk, he⟩
        have ne : k ≠ b+1 := fun eq => e (by rw [← eq, he])
        have := ih.mpr ⟨k, hk, by omega, he⟩
        omega

/-- Hanna's conjecture in both directions, including N = 0. -/
theorem odd_iff_square (N : Nat) : a N % 2 = 1 ↔ ∃ k : Nat, N = k^2 := by
  by_cases h : N = 0
  · subst N
    exact iff_of_true (by simp [a, coeff]) ⟨0, rfl⟩
  · unfold a
    rw [coeff_pairs (by omega : 0 < N)]
    dsimp
    rw [re_parity]
    constructor
    · rintro ⟨k, _, _, he⟩
      exact ⟨k, by rw [Nat.pow_two, he]⟩
    · rintro ⟨k, he⟩
      rw [Nat.pow_two] at he
      have hk : 0 < k := Nat.pos_of_ne_zero (fun eq => h (by rw [he, eq, Nat.zero_mul]))
      exact ⟨k, hk, he ▸ Nat.le_mul_of_pos_right k hk, he⟩

/-! ## Residue classes and primes -/

/-- The sum of the Delannoy weights of all ordered positive factor pairs. -/
def mass (N : Nat) : Int :=
  total N (fun m => if m ∣ N then D m (N/m) else 0)

private theorem total_neg (n : Nat) (f : Nat → Int) :
    total n (fun i => -f i) = -total n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem mass_pos {N : Nat} (hn : 0 < N) : 0 < mass N := by
  suffices h : ∀ b, 0 < b → 0 < total b (fun m => if m ∣ N then D m (N/m) else 0) from
    h N hn
  intro b
  induction b with
  | zero => omega
  | succ b ih =>
    intro _
    rw [total]
    by_cases hb : b = 0
    · subst b
      simpa [total] using (D_pos_odd 1 N).1
    · have := ih (by omega)
      split
      · have := (D_pos_odd (b+1) (N/(b+1))).1
        omega
      · omega

/-- The real parts have a common sign on odd degrees and vanish in degree 2 mod 4. -/
theorem residue_formula {N : Nat} (hn : 0 < N) :
    (N % 4 = 1 → a N = mass N) ∧
    (N % 4 = 2 → a N = 0) ∧
    (N % 4 = 3 → a N = -mass N) := by
  unfold a
  rw [coeff, ite_eq_right (by omega)]
  change (N % 4 = 1 → total N (fun m => (substCoeff N m).1) = mass N) ∧
    (N % 4 = 2 → total N (fun m => (substCoeff N m).1) = 0) ∧
    (N % 4 = 3 → total N (fun m => (substCoeff N m).1) = -mass N)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · apply total_congr
    intro m _ _
    unfold substCoeff
    split
    next d => exact (gf_residues m (N/m)).1 (by rw [Nat.mul_div_cancel' d, h])
    next => rfl
  · apply total_zero
    intro m _ _
    unfold substCoeff
    split
    next d => exact (gf_residues m (N/m)).2.1 (by rw [Nat.mul_div_cancel' d, h])
    next => rfl
  · rw [mass, ← total_neg]
    apply total_congr
    intro m _ _
    unfold substCoeff
    split
    next d => exact (gf_residues m (N/m)).2.2 (by rw [Nat.mul_div_cancel' d, h])
    next => rfl

theorem positive_4n1 (n : Nat) : 0 < a (4*n+1) := by
  rw [(residue_formula (by omega : 0 < 4*n+1)).1 (by omega)]
  exact mass_pos (by omega)

theorem zero_4n2 (n : Nat) : a (4*n+2) = 0 :=
  (residue_formula (by omega)).2.1 (by omega)

theorem negative_4n3 (n : Nat) : a (4*n+3) < 0 := by
  rw [(residue_formula (by omega : 0 < 4*n+3)).2.2 (by omega)]
  have := mass_pos (by omega : 0 < 4*n+3)
  omega

private theorem pow_even (k : Nat) : (-1 : Int)^(2*k) = 1 := by
  rw [Int.pow_mul, show (-1:Int)^2 = 1 by decide, Int.one_pow]

theorem odd_formula {N : Nat} (odd : N % 2 = 1) :
    a N = (-1 : Int)^((N-1)/2) * mass N := by
  obtain ⟨oneCase, _, threeCase⟩ := residue_formula (by omega : 0 < N)
  rcases (by omega : N % 4 = 1 ∨ N % 4 = 3) with h|h
  · rw [oneCase h, show (N-1)/2 = 2*(N/4) by omega, pow_even, Int.one_mul]
  · rw [threeCase h, show (N-1)/2 = 2*(N/4)+1 by omega, Int.pow_succ, pow_even]
    simp

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem prime_mass {p : Nat} (hp : IsPrime p) :
    mass p = 2 * (2 * (p : Int) + 1) := by
  obtain ⟨lb, divisors⟩ := hp
  cases p with
  | zero => omega
  | succ p =>
    rw [mass, total]
    rw [total_single (by decide : 0 < 1) (by omega : 1 ≤ p) (by
      intro i _ hi ni
      have nd : ¬ i ∣ p+1 := fun h => (divisors i h).elim ni (by omega)
      simp [nd])]
    simp only [Nat.one_dvd, ↓reduceIte, Nat.div_one, Nat.dvd_refl,
      Nat.div_self (by omega : 0 < p+1)]
    rw [D_symm (p+1) 1, D_one]
    omega

theorem odd_prime {p : Nat} (hp : IsPrime p) (odd : p % 2 = 1) :
    a p = (-1 : Int)^((p-1)/2) * 2 * (2 * (p : Int) + 1) := by
  rw [odd_formula odd, prime_mass hp, Int.mul_assoc]

end GaussianGf

#print axioms GaussianGf.gf_rational
#print axioms GaussianGf.gf_unique
#print axioms GaussianGf.D_symm
#print axioms GaussianGf.D_pos_odd
#print axioms GaussianGf.D_one
#print axioms GaussianGf.gf_coeff
#print axioms GaussianGf.gf_conj
#print axioms GaussianGf.gf_diag
#print axioms GaussianGf.gf_residues
#print axioms GaussianGf.partial_stable
#print axioms GaussianGf.coeff_pairs
#print axioms GaussianGf.real_integer
#print axioms GaussianGf.odd_iff_square
#print axioms GaussianGf.mass_pos
#print axioms GaussianGf.residue_formula
#print axioms GaussianGf.positive_4n1
#print axioms GaussianGf.zero_4n2
#print axioms GaussianGf.negative_4n3
#print axioms GaussianGf.odd_formula
#print axioms GaussianGf.prime_mass
#print axioms GaussianGf.odd_prime
