import Std

/-!
# A198631 (Schulte) and the type-B Stirling triangle A039755

We work throughout with exponential coefficients, i.e. n! times ordinary
coefficients. No convergence or analytic power series machinery is needed.
The key test polynomial is (X+1) Q_k(X), where Q_k has roots 1,3,...,2k-1.
-/
namespace EulerTypeB

/-- Half-open sum, over 0 ≤ j < n. -/
def sum (n : Nat) (f : Nat → Rat) : Rat :=
  match n with
  | 0 => 0
  | j+1 => sum j f + f j

private theorem sum_congr {n : Nat} {u v : Nat → Rat} (h : ∀ i, i < n → u i = v i) :
    sum n u = sum n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, sum, ih (fun i hi => h i (by omega)), h n (by omega)]

/-- Bidiagonal row multiplication, with its upper boundary made explicit. -/
private theorem row_step (f g u d : Nat → Rat) (n : Nat)
    (htop : f (n+1) = 0) (h0 : g 0 = d 0 * f 0)
    (hs : ∀ k, g (k+1) = f k + d (k+1) * f (k+1)) :
    sum (n+2) (fun k => g k * u k) =
      sum (n+1) (fun k => f k * (u (k+1) + d k * u k)) := by
  have part (m : Nat) :
      sum (m+1) (fun k => g k * u k) =
      sum m (fun k => f k * (u (k+1) + d k * u k)) + d m * f m * u m := by
    induction m with
    | zero => simp only [sum, h0]
    | succ m ih =>
      rw [sum, ih, sum, hs]
      grind
  rw [part, htop, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]

/-- A039755, defined over the naturals. -/
def T : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | n+1, 0 => T n 0
  | n+1, k+1 => T n k + (2*(k+1)+1) * T n (k+1)

private theorem T_above {n k : Nat} (h : n < k) : T n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [T, ih (k := k) (by omega), ih (k := k+1) (by omega), Nat.mul_zero]

/-- Ordinary binomial coefficients by Pascal's rule. -/
def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose n k + choose n (k+1)

private theorem choose_above {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose, ih (k := k) (by omega), ih (k := k+1) (by omega)]

private theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose, ih, choose_above (by omega)]

def signed (n k : Nat) : Rat := (-1 : Rat)^(n-k) * (choose n k : Rat)

private theorem signed_succ (n k : Nat) :
    signed (n+1) (k+1) = signed n k + (-1) * signed n (k+1) := by
  unfold signed
  rw [choose, Rat.natCast_add, Nat.succ_sub_succ_eq_sub]
  by_cases h : k < n
  · rw [show n-k = n-(k+1)+1 by omega, Rat.pow_succ]
    grind
  · rw [choose_above (n := n) (k := k+1) (by omega)]
    simp [Rat.add_zero]

/-- Multiplication of an e.g.f. by exp(-x), equivalently X ↦ X-1 on moments. -/
def translate (u : Nat → Rat) (n : Nat) : Rat :=
  sum (n+1) (fun k => signed n k * u k)

/-- Multiplication of a test polynomial by X-a on the moment side. -/
def factor (a : Rat) (u : Nat → Rat) (n : Nat) : Rat := u (n+1) - a * u n

private theorem signed_self (n : Nat) : signed n n = 1 := by
  simp [signed, choose_self, Rat.pow_zero]

private theorem translate_zero (u : Nat → Rat) : translate u 0 = u 0 := by
  rw [translate, sum, sum, signed_self, Rat.one_mul, Rat.zero_add]

private theorem translate_succ (u : Nat → Rat) (n : Nat) :
    translate u (n+1) = translate (factor 1 u) n := by
  have top : signed n (n+1) = 0 := by
    unfold signed
    rw [choose_above (by omega)]
    simp
  have base : signed (n+1) 0 = (-1) * signed n 0 := by
    have c : choose n 0 = 1 := by cases n <;> rfl
    simp only [signed, choose, c, Nat.sub_zero, Rat.pow_succ]
    grind
  unfold translate
  rw [row_step (signed n) (signed (n+1)) u (fun _ => -1) n top base (signed_succ n)]
  apply sum_congr
  intro i _
  unfold factor
  grind

private theorem translate_linear (u v : Nat → Rat) (a : Rat) (n : Nat) :
    translate (fun j => u j - a * v j) n = translate u n - a * translate v n := by
  unfold translate
  generalize n+1 = m
  induction m with
  | zero => simp [sum, Rat.sub_self]
  | succ m ih =>
    simp only [sum, ih]
    grind

private theorem translate_factor (u : Nat → Rat) (a : Rat) (n : Nat) :
    translate (factor (a+1) u) n = translate u (n+1) - a * translate u n := by
  have e : factor (a+1) u = fun j => factor 1 u j - a * u j := by
    funext j
    unfold factor
    grind
  rw [e, translate_linear, translate_succ]


/-- The exponential coefficients of 2/(1+exp(-x)), defined independently
by division through the series with constant coefficient 2. -/
def r : Nat → Rat
  | 0 => 1
  | n+1 => -(sum (n+1) (fun j => if _h : j < n+1 then signed (n+1) j * r j else 0)) / 2
termination_by n => n

/-- Finite division recurrence for the e.g.f. -/
def EulerRec (u : Nat → Rat) : Prop :=
  u 0 = 1 ∧ ∀ n, 2 * u (n+1) + sum (n+1) (fun j => signed (n+1) j * u j) = 0

theorem r_recurrence : EulerRec r := by
  constructor
  · rw [r]
  · intro n
    have e : sum (n+1) (fun j => if _h : j < n+1 then signed (n+1) j * r j else 0) =
        sum (n+1) (fun j => signed (n+1) j * r j) := by
      apply sum_congr
      intro i h
      simp only [dite_eq_left h]
    rw [r, e, Rat.mul_comm, Rat.div_mul_cancel (by decide), Rat.neg_add_cancel]

theorem r_unique {u : Nat → Rat} (h : EulerRec u) : u = r := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact h.1.trans r_recurrence.1.symm
    | succ n =>
      have e : sum (n+1) (fun j => signed (n+1) j * u j) =
          sum (n+1) (fun j => signed (n+1) j * r j) := by
        apply sum_congr
        intro i hi
        rw [ih i hi]
      have a := h.2 n
      have b := r_recurrence.2 n
      rw [e] at a
      grind

/-- Coefficientwise equation (1+exp(-x)) U(x) = 2. -/
theorem egf_iff (u : Nat → Rat) :
    (∀ n, u n + translate u n = if n = 0 then 2 else 0) ↔ EulerRec u := by
  constructor
  · intro h
    constructor
    · have e := h 0
      rw [translate_zero, ite_eq_left rfl] at e
      grind
    · intro n
      have e := h (n+1)
      rw [translate, sum, signed_self, Rat.one_mul, ite_eq_right (Nat.succ_ne_zero n)] at e
      grind
  · intro h n
    cases n with
    | zero => rw [translate_zero, h.1, ite_eq_left rfl]; grind
    | succ n =>
      rw [translate, sum, signed_self, Rat.one_mul, ite_eq_right (Nat.succ_ne_zero n)]
      have := h.2 n
      grind

theorem r_egf (n : Nat) : r n + translate r n = if n = 0 then 2 else 0 :=
  (egf_iff r).2 r_recurrence n

/-- U(x) + exp(-x) V(x) = c in exponential coefficients. -/
private def Pair (u v : Nat → Rat) (c : Rat) : Prop :=
  ∀ n, u n + translate v n = if n = 0 then c else 0

private theorem pair_step {u v : Nat → Rat} {c : Rat} (h : Pair u v c) (a : Rat) :
    Pair (factor a u) (factor (a+1) v) (-a * c) := by
  intro n
  rw [translate_factor, factor]
  have hn := h n
  have hs := h (n+1)
  rw [ite_eq_right (Nat.succ_ne_zero n)] at hs
  split <;> grind

private theorem factor_comm (a b : Rat) (u : Nat → Rat) :
    factor a (factor b u) = factor b (factor a u) := by
  funext n
  simp only [factor]
  grind


/-- A001147(k) = (2k-1)!!, with the empty product equal to one. -/
def oddFact : Nat → Nat
  | 0 => 1
  | k+1 => (2*k+1) * oddFact k

/-- If L(X^n) = r(n), this is L(Q_k(X) X^n), with Q_0 = 1 and
Q_{k+1}(X) = (X-(2k+1)) Q_k(X). -/
def moment : Nat → Nat → Rat
  | 0 => r
  | k+1 => factor (2*(k : Rat)+1) (moment k)

/-- Apply the Euler relation to F = (X+1) Q_k(X) and F(X-1).
The middle sequence v represents F(X-1). The last sequence represents
F(X-2) = Q_{k+1}(X). Both identities hold against all monomial tests. -/
private theorem consecutive (k : Nat) :
    ∃ v, Pair (factor (-1) (moment k)) v (2 * ((-1 : Rat)^k * (oddFact k : Rat))) ∧
      Pair v (moment (k+1)) 0 := by
  induction k with
  | zero =>
    have hu : Pair r r 2 := r_egf
    have left := pair_step hu (-1)
    have right := pair_step hu 0
    rw [Rat.neg_add_cancel, Rat.neg_neg, Rat.one_mul] at left
    rw [Rat.zero_add, Rat.neg_zero, Rat.zero_mul] at right
    rw [moment, moment, moment, oddFact, Rat.pow_zero]
    refine ⟨factor 0 r, ?_, ?_⟩
    · simpa using left
    · simpa [Rat.zero_add] using right
  | succ k ih =>
    obtain ⟨v, hv, hw⟩ := ih
    let a : Rat := 2*(k : Rat)+1
    have left := pair_step hv a
    have right := pair_step hw (a+1)
    rw [factor_comm a (-1)] at left
    rw [Rat.mul_zero] at right
    refine ⟨factor (a+1) v, ?_, ?_⟩
    · rw [moment, oddFact, Rat.natCast_mul, Rat.natCast_add, Rat.natCast_mul, Rat.pow_succ]
      have e : -a * (2 * ((-1 : Rat)^k * (oddFact k : Rat))) =
          2 * ((-1 : Rat)^k * -1 * ((((2 : Nat) : Rat) * k + ((1 : Nat) : Rat)) * oddFact k)) := by
        unfold a
        grind
      rw [← e]
      exact left
    · rw [moment, Rat.natCast_add, show 2*((k : Rat)+((1 : Nat) : Rat))+1 = a+1+1 by
        unfold a; grind]
      exact right

/-- Evaluation on the odd falling factorial basis. -/
theorem basis_value (k : Nat) :
    moment k 0 = (-1 : Rat)^k * (oddFact k : Rat) / ((k : Rat)+1) := by
  obtain ⟨v, hu, hv⟩ := consecutive k
  have l := hu 0
  have h := hv 0
  rw [translate_zero, ite_eq_left rfl, factor] at l
  rw [translate_zero, ite_eq_left rfl, moment, factor] at h
  have eq : moment k 0 * ((k : Rat)+1) = (-1 : Rat)^k * (oddFact k : Rat) := by
    grind
  have nz : (k : Rat)+1 ≠ 0 := by
    have hp : ((k+1 : Nat) : Rat) ≠ 0 :=
      Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos k))
    simpa [Rat.natCast_add] using hp
  rw [← eq, Rat.mul_div_cancel nz]

/-- The connection coefficients X^n = Σ_k T(n,k) Q_k(X), evaluated
against L after multiplication by any X^t. -/
theorem moment_expansion (n t : Nat) :
    r (t+n) = sum (n+1) (fun k => (T n k : Rat) * moment k t) := by
  induction n generalizing t with
  | zero => simp [sum, T, moment, Rat.zero_add]
  | succ n ih =>
    have step := row_step (fun k => (T n k : Rat)) (fun k => (T (n+1) k : Rat))
      (fun k => moment k t) (fun k => 2*(k : Rat)+1) n
      (by simp [T_above (n := n) (k := n+1) (by omega)])
      (by simp [T, Rat.zero_add])
      (by intro k; rw [T]; simp only [Rat.natCast_add, Rat.natCast_mul]; grind)
    rw [step, show t+(n+1) = (t+1)+n by omega, ih]
    apply sum_congr
    intro k _
    rw [moment, factor, Rat.sub_add_cancel]

/-- Werner Schulte's formula from A198631, for every n including zero. -/
theorem schulte (n : Nat) :
    r n = sum (n+1) (fun k =>
      (oddFact k : Rat) * (T n k : Rat) * (-1 : Rat)^k / ((k : Rat)+1)) := by
  have h := moment_expansion n 0
  rw [Nat.zero_add] at h
  rw [h]
  apply sum_congr
  intro k _
  rw [basis_value, Rat.div_def, Rat.div_def]
  grind

/-- A characterization in both directions, independent of the choice of r. -/
theorem schulte_iff (u : Nat → Rat) :
    EulerRec u ↔ ∀ n, u n = sum (n+1) (fun k =>
      (oddFact k : Rat) * (T n k : Rat) * (-1 : Rat)^k / ((k : Rat)+1)) := by
  constructor
  · intro h
    rw [r_unique h]
    exact schulte
  · intro h
    have e : u = r := funext fun n => (h n).trans (schulte n).symm
    rw [e]
    exact r_recurrence

#print axioms r_recurrence
#print axioms r_unique
#print axioms egf_iff
#print axioms r_egf
#print axioms basis_value
#print axioms moment_expansion
#print axioms schulte
#print axioms schulte_iff

end EulerTypeB
