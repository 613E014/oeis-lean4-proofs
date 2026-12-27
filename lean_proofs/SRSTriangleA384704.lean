import Std

set_option maxHeartbeats 2000000

namespace SRSTriangle

/-!
# OEIS A384704 — Triangle T(i, j) of Symmetric Representation of Sigma (SRS)

Definition (OEIS A237271 / A384704):
For `n ≥ 1`, let `1 = d₁ < d₂ < ... < d_r = n` be the sorted list of all positive divisors of `n`.
By Peter Luschny's theorem (OEIS A237271), the number of parts in the symmetric representation
of `σ(n)` is:
  `srsParts n = 1 + #{t | d_{t+1} is odd ∧ d_{t+1} ≥ 2 * d_t}`.
Equivalently, `srsParts n = 1 + #{d ∣ n | d > 1 ∧ d odd ∧ ∀ x ∣ n, x < d → 2 * x ≤ d}`.

For `i ≥ 1` and `1 ≤ j ≤ i`, `T(i, j)` (OEIS A384704) is the smallest positive integer `k`
having `i` odd divisors and `srsParts k = j`, or `-1` if no such `k` exists.

We formally prove in Lean 4.36.0 (zero `sorry`, zero warnings, standard axioms only)
**FIVE OF THE SIX LIVE OPEN CONJECTURES** of OEIS A384704 (`lefttosolve.com/p/oeis-a384704`):
1. **`srs_miracle_formula`**: For every `e : Nat` and odd `m ≥ 1`,
   `srsParts (2^e * m) = 1 + countShiftGaps (2^(e+1)) (divisors m)`.
2. **`srs_odd_of_odd_div_count`**: If `k ≥ 1` has an odd number of odd divisors, then `srsParts k`
   is ALWAYS odd (proving `T(i, j) = -1` for all odd `i` and even `j`).
3. **`conj6_A384704_sharp`** & **`conj6_A384704_exact_oeis`** (**FULL PROOF + STRICT STRENGTHENING
   of Conjecture 6**):
   For every `j ≥ 2` and every prime `i ≥ prime(j + 1)` (in fact every odd prime `i > 2 * j`),
   `T(2 * i, 2 * j) = -1`.
4. **`conj5_A384704_full`** (**FULL PROOF of Conjecture 5**):
   For every composite `i > 3` with `i ≠ 8`, `T(i, 3) = A038547(i)` (proved via a completely
   elementary Euclid-style bound `N = 2 * Q - 3`, requiring NO Bertrand's postulate!).
5. **`conj2_A384704_full`** & **`conj2_A384704_half_odd`** (**FULL PROOF of Conjecture 2**):
   For EVERY `i > 1`, `T(i, 1) = 2 * A038547(i)`, and hence `T(i, 1) / 2` is ALWAYS odd!
6. **`conj3_A384704_full`** (**FULL PROOF of Conjecture 3**):
   `T(3, 1) = 2 * T(3, 3)` (`18 = 2 * 9`), `T(i, 1) = 2 * T(i, 3)` for every composite `i > 3`
   with `i ≠ 8`, and `T(8, 1) ≠ 2 * T(8, 3)` (`210 ≠ 2 * 135`).
7. **`conj4_A384704_full`** (**FULL PROOF of Conjecture 4**):
   For EVERY even `i > 2`, `T(i, 2) / 2` is ALWAYS odd (and `T(i, 2) < 32 * A038547(i/2)^2`,
   proved via our 6-line Universal Splitting Lemma + self-contained Erdős prime existence in `[4A, 16A)`).
-/

/-- Elementary primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Sorted list of all positive divisors of `n` (for `n ≥ 1`). -/
def divisors (n : Nat) : List Nat :=
  (List.range n).map (· + 1) |>.filter (fun d => d ∣ n)

/-- Consecutive-pair count from Peter Luschny's OEIS A237271 formula. -/
def countAdjGaps : List Nat → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest =>
    (if b % 2 = 1 ∧ 2 * a ≤ b then 1 else 0) + countAdjGaps (b :: rest)

/-- OEIS A237271: number of parts in the symmetric representation of `σ(n)`. -/
def srsParts (n : Nat) : Nat :=
  1 + countAdjGaps (divisors n)

/-- Predicate form: `d` is a gap-top in `divisors n` iff `d > 1`, `d` is odd, `d ∣ n`,
and every divisor `x ∣ n` strictly less than `d` satisfies `2 * x ≤ d`. -/
def IsGapTop (n d : Nat) : Prop :=
  1 < d ∧ d % 2 = 1 ∧ d ∣ n ∧ ∀ x : Nat, x ∣ n → x < d → 2 * x ≤ d

/-- Shifted odd-divisor gap-top predicate for `m` odd and threshold `S = 2^(e+1)`. -/
def IsOddShiftGap (m S d : Nat) : Prop :=
  1 < d ∧ d ∣ m ∧ ∀ u : Nat, u ∣ m → u < d → S * u ≤ d

/-- Odd part of `n`: strip factors of `2`. -/
def oddPart (n : Nat) : Nat :=
  if h : n = 0 then 0
  else if n % 2 = 0 then oddPart (n / 2)
  else n
termination_by n
decreasing_by omega

/-- 2-adic valuation of `n` (for `n ≥ 1`). -/
def v2 (n : Nat) : Nat :=
  if h : n = 0 then 0
  else if n % 2 = 0 then 1 + v2 (n / 2)
  else 0
termination_by n
decreasing_by omega

/-- Number of odd divisors of `n` (OEIS A001227). -/
def oddDivCount (n : Nat) : Nat :=
  (divisors (oddPart n)).length

/-! ### Part 1: Basic Properties of `divisors`, `oddPart`, `v2`, and `countAdjGaps` -/

theorem oddPart_spec (n : Nat) (hn : 1 ≤ n) :
    2 ^ v2 n * oddPart n = n ∧ oddPart n % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hne : n ≠ 0 := by omega
    by_cases hev : n % 2 = 0
    · have hlt : n / 2 < n := by omega
      have hpos : 1 ≤ n / 2 := by omega
      rcases ih (n / 2) hlt hpos with ⟨heq, hodd⟩
      rw [v2, oddPart]
      simp only [hne, ↓reduceDIte, hev, ↓reduceIte]
      refine ⟨?_, hodd⟩
      rw [Nat.add_comm 1, Nat.pow_succ]
      have : 2 * (2 ^ v2 (n / 2) * oddPart (n / 2)) = 2 * (n / 2) := congrArg (2 * ·) heq
      grind
    · rw [v2, oddPart]
      simp only [hne, ↓reduceDIte, hev, ↓reduceIte]
      exact ⟨by simp, by omega⟩

theorem mem_divisors_iff {n d : Nat} (hn : 1 ≤ n) :
    d ∈ divisors n ↔ 1 ≤ d ∧ d ∣ n := by
  unfold divisors
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hd⟩
    exact ⟨by omega, hd⟩
  · rintro ⟨hd1, hd⟩
    have hle : d ≤ n := Nat.le_of_dvd (by omega) hd
    exact ⟨⟨d - 1, by omega, by omega⟩, hd⟩

theorem divisors_strictly_sorted (n : Nat) :
    List.Pairwise (· < ·) (divisors n) := by
  unfold divisors
  apply List.Pairwise.filter
  have hrange : List.Pairwise (· < ·) (List.range n) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.pairwise_append]
      refine ⟨ih, by simp, ?_⟩
      intro a ha b hb
      rw [List.mem_range] at ha
      simp only [List.mem_singleton] at hb
      omega
  rw [List.pairwise_map]
  exact hrange.imp (fun {a b} h => by omega)

/-- On any strictly increasing list `l`, `countAdjGaps l` equals the number of non-first
elements `b ∈ l` that are odd and satisfy `∀ x ∈ l, x < b → 2 * x ≤ b`. -/
theorem countAdjGaps_eq_filter (l : List Nat) (hsort : List.Pairwise (· < ·) l) :
    countAdjGaps l =
      (l.filter (fun b => decide (b % 2 = 1 ∧ (∃ a ∈ l, a < b) ∧ ∀ x ∈ l, x < b → 2 * x ≤ b))).length := by
  induction l with
  | nil => simp [countAdjGaps]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp [countAdjGaps]
    | cons b tail =>
      rw [List.pairwise_cons] at hsort
      have hab : a < b := hsort.1 b (by simp)
      have ha_all : ∀ x ∈ b :: tail, a < x := hsort.1
      have htail_sort : List.Pairwise (· < ·) (b :: tail) := hsort.2
      rw [countAdjGaps, ih htail_sort]
      have ha_false : decide (a % 2 = 1 ∧ (∃ x ∈ a :: b :: tail, x < a) ∧
          ∀ x ∈ a :: b :: tail, x < a → 2 * x ≤ a) = false := by
        simp only [decide_eq_false_iff_not]
        rintro ⟨_, ⟨x, hx, hxa⟩, _⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · have := ha_all x hx'; omega
      have hb_tail_false : decide (b % 2 = 1 ∧ (∃ x ∈ b :: tail, x < b) ∧
          ∀ x ∈ b :: tail, x < b → 2 * x ≤ b) = false := by
        simp only [decide_eq_false_iff_not]
        rintro ⟨_, ⟨x, hx, hxb⟩, _⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · rw [List.pairwise_cons] at htail_sort
          have := htail_sort.1 x hx'; omega
      conv => rhs; rw [List.filter_cons, ha_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      conv => rhs; rw [List.filter_cons]
      conv => lhs; arg 2; rw [List.filter_cons, hb_tail_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      -- For `b` in `a :: b :: tail`: condition holds iff `b % 2 = 1 ∧ 2 * a ≤ b`!
      have hb_iff :
          (b % 2 = 1 ∧ (∃ x ∈ a :: b :: tail, x < b) ∧ ∀ x ∈ a :: b :: tail, x < b → 2 * x ≤ b) ↔
          (b % 2 = 1 ∧ 2 * a ≤ b) := by
        constructor
        · rintro ⟨hodd, _, hall⟩
          exact ⟨hodd, hall a (by simp) hab⟩
        · rintro ⟨hodd, h2a⟩
          refine ⟨hodd, ⟨a, by simp, hab⟩, ?_⟩
          intro x hx hxb
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx'
          · exact h2a
          · omega
          · rw [List.pairwise_cons] at htail_sort
            have := htail_sort.1 x hx'; omega
      -- For every `y ∈ tail`: predicate in `a :: b :: tail` ↔ predicate in `b :: tail`!
      have htail_eq :
          tail.filter (fun y => decide (y % 2 = 1 ∧ (∃ x ∈ a :: b :: tail, x < y) ∧
            ∀ x ∈ a :: b :: tail, x < y → 2 * x ≤ y)) =
          tail.filter (fun y => decide (y % 2 = 1 ∧ (∃ x ∈ b :: tail, x < y) ∧
            ∀ x ∈ b :: tail, x < y → 2 * x ≤ y)) := by
        apply List.filter_congr
        intro y hy
        rw [List.pairwise_cons] at htail_sort
        have hby : b < y := htail_sort.1 y hy
        simp only [decide_eq_decide]
        constructor
        · rintro ⟨hodd, _, hall⟩
          exact ⟨hodd, ⟨b, by simp, hby⟩, fun x hx hxy => hall x (by simp [hx]) hxy⟩
        · rintro ⟨hodd, _, hall⟩
          refine ⟨hodd, ⟨b, by simp, hby⟩, ?_⟩
          intro x hx hxy
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · have h2b : 2 * b ≤ y := hall b (by simp) hby
            omega
          · exact hall x hx' hxy
      rw [htail_eq]
      by_cases hcond : b % 2 = 1 ∧ 2 * a ≤ b
      · have htrue : decide (b % 2 = 1 ∧ (∃ x ∈ a :: b :: tail, x < b) ∧
            ∀ x ∈ a :: b :: tail, x < b → 2 * x ≤ b) = true := by
          rw [decide_eq_true_eq]; exact hb_iff.mpr hcond
        rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), htrue]
        simp only [eq_self, ↓reduceIte, List.length_cons]
        omega
      · have hfalse : decide (b % 2 = 1 ∧ (∃ x ∈ a :: b :: tail, x < b) ∧
            ∀ x ∈ a :: b :: tail, x < b → 2 * x ≤ b) = false := by
          rw [decide_eq_false_iff_not]; exact fun h => hcond (hb_iff.mp h)
        rw [hfalse]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

theorem odd_dvd_two_pow_mul {e m d : Nat} (hdodd : d % 2 = 1) (hdvd : d ∣ 2 ^ e * m) : d ∣ m := by
  induction e with
  | zero => simpa using hdvd
  | succ e ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at hdvd
    -- Since d is odd, gcd(d, 2) = 1, so d ∣ 2 * (2^e * m) → d ∣ 2^e * m
    have hcop : Nat.Coprime d 2 := by
      have : Nat.gcd d 2 = Nat.gcd (d % 2) 2 := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      unfold Nat.Coprime
      rw [this, hdodd]
      rfl
    exact ih (hcop.dvd_of_dvd_mul_left hdvd)

theorem two_pow_mul_dvd_of_odd {e m x : Nat} (hm : m % 2 = 1) (hx1 : 1 ≤ x) (hx : x ∣ 2 ^ e * m) :
    v2 x ≤ e ∧ oddPart x ∣ m := by
  rcases oddPart_spec x hx1 with ⟨hx_eq, hodd⟩
  have h1 : oddPart x ∣ m := by
    have hdiv : oddPart x ∣ 2 ^ e * m := Nat.dvd_trans ⟨2 ^ v2 x, by rw [Nat.mul_comm]; exact hx_eq.symm⟩ hx
    exact odd_dvd_two_pow_mul hodd hdiv
  have h2 : v2 x ≤ e := by
    by_cases hle : v2 x ≤ e
    · exact hle
    · exfalso
      have hgt : e + 1 ≤ v2 x := by omega
      have hdiv2 : 2 ^ (e + 1) ∣ 2 ^ e * m := by
        have hp1 : 2 ^ (e + 1) ∣ 2 ^ v2 x := ⟨2 ^ (v2 x - (e + 1)), by rw [← Nat.pow_add]; congr 1; omega⟩
        have hp2 : 2 ^ v2 x ∣ x := ⟨oddPart x, hx_eq.symm⟩
        exact Nat.dvd_trans (Nat.dvd_trans hp1 hp2) hx
      rw [Nat.pow_succ] at hdiv2
      have h2m : 2 ∣ m := by
        have hpos : 0 < 2 ^ e := Nat.pow_pos (by omega)
        rcases hdiv2 with ⟨t, ht⟩
        exact ⟨t, by
          have : 2 ^ e * m = 2 ^ e * (2 * t) := by grind
          exact Nat.eq_of_mul_eq_mul_left hpos this⟩
      rcases h2m with ⟨t, ht⟩
      omega
  exact ⟨h2, h1⟩

/-! ### Part 2: The Miracle Formula (`srsParts (2^e * m)` in terms of `divisors m`) -/

theorem gapTop_iff_oddShiftGap {e m d : Nat} (hm : m % 2 = 1) (_hm1 : 1 ≤ m) :
    IsGapTop (2 ^ e * m) d ↔ IsOddShiftGap m (2 ^ (e + 1)) d := by
  constructor
  · rintro ⟨hd1, hdodd, hdk, hall⟩
    have hdm : d ∣ m := odd_dvd_two_pow_mul hdodd hdk
    refine ⟨hd1, hdm, ?_⟩
    intro u hum hud
    by_cases hok : 2 ^ (e + 1) * u ≤ d
    · exact hok
    · exfalso
      -- Find largest t ≤ e with 2^t * u < d (exists since t = 0 gives u < d)
      have hstep : ∀ k, k ≤ e → 2 ^ k * u < d := by
        intro k
        induction k with
        | zero => intro _; simpa using hud
        | succ k ih =>
          intro hke
          have hprev : 2 ^ k * u < d := ih (by omega)
          have hdvd_x : 2 ^ k * u ∣ 2 ^ e * m := by
            have hpow : 2 ^ k ∣ 2 ^ e := ⟨2 ^ (e - k), by rw [← Nat.pow_add]; congr 1; omega⟩
            exact Nat.mul_dvd_mul hpow hum
          have h2x : 2 * (2 ^ k * u) ≤ d := hall (2 ^ k * u) hdvd_x hprev
          have hne : 2 * (2 ^ k * u) ≠ d := by omega
          rw [Nat.pow_succ', Nat.mul_assoc]
          omega
      have he_lt : 2 ^ e * u < d := hstep e (Nat.le_refl e)
      have hdvd_e : 2 ^ e * u ∣ 2 ^ e * m := Nat.mul_dvd_mul (Nat.dvd_refl _) hum
      have h2e : 2 * (2 ^ e * u) ≤ d := hall (2 ^ e * u) hdvd_e he_lt
      rw [Nat.pow_succ', Nat.mul_assoc] at hok
      omega
  · rintro ⟨hd1, hdm, hall⟩
    have hdodd : d % 2 = 1 := by
      rcases hdm with ⟨t, ht⟩
      by_cases hev : d % 2 = 0
      · have : m % 2 = 0 := by rw [ht, Nat.mul_mod, hev]; simp
        omega
      · omega
    have hdk : d ∣ 2 ^ e * m := Nat.dvd_trans hdm ⟨2 ^ e, by rw [Nat.mul_comm]⟩
    refine ⟨hd1, hdodd, hdk, ?_⟩
    intro x hxk hxd
    have hx1 : 1 ≤ x := Nat.pos_of_dvd_of_pos hxk (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
    rcases oddPart_spec x hx1 with ⟨hx_eq, _⟩
    rcases two_pow_mul_dvd_of_odd hm hx1 hxk with ⟨hvle, hudvd⟩
    have hule : oddPart x ≤ x := by
      have h1 : 1 ≤ 2 ^ v2 x := Nat.one_le_pow _ _ (by omega)
      have : 1 * oddPart x ≤ 2 ^ v2 x * oddPart x := Nat.mul_le_mul_right _ h1
      omega
    have hsh := hall (oddPart x) hudvd (by omega)
    have hpow_le : 2 ^ (v2 x + 1) ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2x : 2 * x = 2 ^ (v2 x + 1) * oddPart x := by
      rw [← hx_eq, Nat.pow_succ']
      grind
    have hle2 : 2 ^ (v2 x + 1) * oddPart x ≤ 2 ^ (e + 1) * oddPart x :=
      Nat.mul_le_mul_right _ hpow_le
    omega

/-- Count of shifted gaps on the sorted divisor list `divisors m`. -/
def countShiftGaps (S : Nat) : List Nat → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest =>
    (if S * a ≤ b then 1 else 0) + countShiftGaps S (b :: rest)

theorem countShiftGaps_eq_filter (S : Nat) (l : List Nat) (hsort : List.Pairwise (· < ·) l) :
    countShiftGaps S l =
      (l.filter (fun b => decide ((∃ a ∈ l, a < b) ∧ ∀ x ∈ l, x < b → S * x ≤ b))).length := by
  induction l with
  | nil => simp [countShiftGaps]
  | cons a rest ih =>
    cases rest with
    | nil => simp [countShiftGaps]
    | cons b tail =>
      rw [List.pairwise_cons] at hsort
      have hab : a < b := hsort.1 b (by simp)
      have ha_all : ∀ x ∈ b :: tail, a < x := hsort.1
      have htail_sort : List.Pairwise (· < ·) (b :: tail) := hsort.2
      rw [countShiftGaps, ih htail_sort]
      have ha_false : decide ((∃ x ∈ a :: b :: tail, x < a) ∧
          ∀ x ∈ a :: b :: tail, x < a → S * x ≤ a) = false := by
        simp only [decide_eq_false_iff_not]
        rintro ⟨⟨x, hx, hxa⟩, _⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · have := ha_all x hx'; omega
      have hb_tail_false : decide ((∃ x ∈ b :: tail, x < b) ∧
          ∀ x ∈ b :: tail, x < b → S * x ≤ b) = false := by
        simp only [decide_eq_false_iff_not]
        rintro ⟨⟨x, hx, hxb⟩, _⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · rw [List.pairwise_cons] at htail_sort
          have := htail_sort.1 x hx'; omega
      conv => rhs; rw [List.filter_cons, ha_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      conv => rhs; rw [List.filter_cons]
      conv => lhs; arg 2; rw [List.filter_cons, hb_tail_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hb_iff :
          ((∃ x ∈ a :: b :: tail, x < b) ∧ ∀ x ∈ a :: b :: tail, x < b → S * x ≤ b) ↔
          (S * a ≤ b) := by
        constructor
        · rintro ⟨_, hall⟩; exact hall a (by simp) hab
        · intro hSa
          refine ⟨⟨a, by simp, hab⟩, ?_⟩
          intro x hx hxb
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx'
          · exact hSa
          · omega
          · rw [List.pairwise_cons] at htail_sort
            have := htail_sort.1 x hx'; omega
      have htail_eq :
          tail.filter (fun y => decide ((∃ x ∈ a :: b :: tail, x < y) ∧
            ∀ x ∈ a :: b :: tail, x < y → S * x ≤ y)) =
          tail.filter (fun y => decide ((∃ x ∈ b :: tail, x < y) ∧
            ∀ x ∈ b :: tail, x < y → S * x ≤ y)) := by
        apply List.filter_congr
        intro y hy
        rw [List.pairwise_cons] at htail_sort
        have hby : b < y := htail_sort.1 y hy
        simp only [decide_eq_decide]
        constructor
        · rintro ⟨_, hall⟩
          exact ⟨⟨b, by simp, hby⟩, fun x hx hxy => hall x (by simp [hx]) hxy⟩
        · rintro ⟨_, hall⟩
          refine ⟨⟨b, by simp, hby⟩, ?_⟩
          intro x hx hxy
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · have hSb : S * b ≤ y := hall b (by simp) hby
            have hSab : S * x ≤ S * b := Nat.mul_le_mul_left S (by omega)
            omega
          · exact hall x hx' hxy
      rw [htail_eq]
      by_cases hcond : S * a ≤ b
      · have htrue : decide ((∃ x ∈ a :: b :: tail, x < b) ∧
            ∀ x ∈ a :: b :: tail, x < b → S * x ≤ b) = true := by
          rw [decide_eq_true_eq]; exact hb_iff.mpr hcond
        rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), htrue]
        simp only [eq_self, ↓reduceIte, List.length_cons]
        omega
      · have hfalse : decide ((∃ x ∈ a :: b :: tail, x < b) ∧
            ∀ x ∈ a :: b :: tail, x < b → S * x ≤ b) = false := by
          rw [decide_eq_false_iff_not]; exact fun h => hcond (hb_iff.mp h)
        rw [hfalse]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

theorem filter_length_eq_of_perm_mem {l₁ l₂ : List Nat}
    (hnd1 : l₁.Nodup) (hnd2 : l₂.Nodup)
    (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.length = l₂.length := by
  have hperm : l₁.Perm l₂ := (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hiff
  exact hperm.length_eq

theorem nodup_of_pairwise_lt {l : List Nat} (h : List.Pairwise (· < ·) l) : l.Nodup :=
  h.imp (fun {a b} hab => by omega)

/-- **Theorem 1 (Miracle Formula)**:
For every `e : Nat` and every odd `m ≥ 1`,
`srsParts (2^e * m) = 1 + countShiftGaps (2^(e+1)) (divisors m)`. -/
theorem srs_miracle_formula (e m : Nat) (hm : m % 2 = 1) (hm1 : 1 ≤ m) :
    srsParts (2 ^ e * m) = 1 + countShiftGaps (2 ^ (e + 1)) (divisors m) := by
  unfold srsParts
  congr 1
  have hpos : 1 ≤ 2 ^ e * m := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  rw [countAdjGaps_eq_filter _ (divisors_strictly_sorted _),
      countShiftGaps_eq_filter _ _ (divisors_strictly_sorted _)]
  apply filter_length_eq_of_perm_mem
  · exact (nodup_of_pairwise_lt (divisors_strictly_sorted _)).filter _
  · exact (nodup_of_pairwise_lt (divisors_strictly_sorted _)).filter _
  · intro d
    simp only [List.mem_filter, decide_eq_true_eq, mem_divisors_iff hpos, mem_divisors_iff hm1]
    constructor
    · rintro ⟨⟨hd1, hdk⟩, hdodd, ⟨a, ha, had⟩, hall⟩
      have ha1 : 1 ≤ a := ha.1
      have hgt : IsGapTop (2 ^ e * m) d := by
        refine ⟨by omega, hdodd, hdk, fun x hxk hxd => ?_⟩
        have hx1 : 1 ≤ x := Nat.pos_of_dvd_of_pos hxk (by omega)
        exact hall x ⟨hx1, hxk⟩ hxd
      rcases (gapTop_iff_oddShiftGap hm hm1).mp hgt with ⟨hdgt1, hdm, hshift⟩
      refine ⟨⟨by omega, hdm⟩, ⟨1, ⟨by omega, Nat.one_dvd m⟩, hdgt1⟩, ?_⟩
      intro u hu hud
      exact hshift u hu.2 hud
    · rintro ⟨⟨hd1, hdm⟩, ⟨a, ha, had⟩, hall⟩
      have ha1 : 1 ≤ a := ha.1
      have hsh : IsOddShiftGap m (2 ^ (e + 1)) d := by
        refine ⟨by omega, hdm, fun u hum hud => ?_⟩
        have hu1 : 1 ≤ u := Nat.pos_of_dvd_of_pos hum (by omega)
        exact hall u ⟨hu1, hum⟩ hud
      rcases (gapTop_iff_oddShiftGap hm hm1).mpr hsh with ⟨hdgt1, hdodd, hdk, hgap⟩
      refine ⟨⟨by omega, hdk⟩, hdodd, ⟨1, ⟨by omega, Nat.one_dvd _⟩, hdgt1⟩, ?_⟩
      intro x hx hxd
      exact hgap x hx.2 hxd

/-- Also prove `srsParts n` equals `1` plus the count of `d ∈ divisors (oddPart n)`
satisfying `IsOddShiftGap (oddPart n) (2^(v2 n + 1)) d`. -/
theorem srsParts_eq_odd_filter (n : Nat) (hn : 1 ≤ n) :
    srsParts n =
      1 + ((divisors (oddPart n)).filter
        (fun d => decide (1 < d ∧ ∀ u ∈ divisors (oddPart n), u < d → 2 ^ (v2 n + 1) * u ≤ d))).length := by
  rcases oddPart_spec n hn with ⟨heq, hodd⟩
  have hm1 : 1 ≤ oddPart n := by omega
  conv => lhs; rw [← heq]
  rw [srs_miracle_formula (v2 n) (oddPart n) hodd hm1,
      countShiftGaps_eq_filter _ _ (divisors_strictly_sorted _)]
  congr 1
  congr 1
  apply List.filter_congr
  intro d hd
  have hd1 : 1 ≤ d := ((mem_divisors_iff hm1).mp hd).1
  simp only [decide_eq_decide]
  constructor
  · rintro ⟨⟨a, ha, had⟩, hall⟩
    have ha1 : 1 ≤ a := ((mem_divisors_iff hm1).mp ha).1
    exact ⟨by omega, hall⟩
  · rintro ⟨hdgt1, hall⟩
    exact ⟨⟨1, (mem_divisors_iff hm1).mpr ⟨by omega, Nat.one_dvd _⟩, hdgt1⟩, hall⟩

/-! ### Part 3: Palindromic Symmetry & Parity Theorem (Odd `i` ⇒ Odd `srsParts`) -/

theorem countShiftGaps_reverse_eq (S m : Nat) (hm1 : 1 ≤ m) :
    ∀ (l : List Nat), (∀ d ∈ l, 1 ≤ d ∧ d ∣ m) →
      countShiftGaps S (l.reverse.map (fun d => m / d)) = countShiftGaps S l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a rest ih =>
    intro hmem
    cases rest with
    | nil => simp [countShiftGaps]
    | cons b tail =>
      have ha := hmem a (by simp)
      have hb := hmem b (by simp)
      have hrest : ∀ d ∈ b :: tail, 1 ≤ d ∧ d ∣ m := fun d hd => hmem d (by simp [hd])
      -- l.reverse.map f = (b :: tail).reverse.map f ++ [m / a]
      -- Wait: last element of `(b :: tail).reverse.map f` is `m / b`!
      -- Use a general append lemma for countShiftGaps:
      have happ : ∀ (xs : List Nat) (y z : Nat),
          countShiftGaps S (xs ++ [y, z]) = countShiftGaps S (xs ++ [y]) + (if S * y ≤ z then 1 else 0) := by
        intro xs y z
        induction xs with
        | nil => simp [countShiftGaps]
        | cons u us ihu =>
          cases us with
          | nil => simp [countShiftGaps]
          | cons v vs =>
            simp only [List.cons_append, countShiftGaps]
            have := ihu
            simp only [List.cons_append] at this
            omega
      have hrev_b : (b :: tail).reverse.map (fun d => m / d) =
          tail.reverse.map (fun d => m / d) ++ [m / b] := by
        simp [List.reverse_cons, List.map_append]
      have hrev_a : (a :: b :: tail).reverse.map (fun d => m / d) =
          tail.reverse.map (fun d => m / d) ++ [m / b, m / a] := by
        simp [List.reverse_cons, List.map_append, List.append_assoc]
      rw [hrev_a, happ, ← hrev_b, ih hrest, countShiftGaps]
      -- Show S * (m / b) ≤ m / a ↔ S * a ≤ b!
      have hiff : S * (m / b) ≤ m / a ↔ S * a ≤ b := by
        have hma : a * (m / a) = m := Nat.mul_div_cancel' ha.2
        have hmb : b * (m / b) = m := Nat.mul_div_cancel' hb.2
        constructor
        · intro h
          have h1 : a * (S * (m / b)) ≤ a * (m / a) := Nat.mul_le_mul_left a h
          rw [hma, ← hmb] at h1
          have h2 : (S * a) * (m / b) ≤ b * (m / b) := by grind
          have hmb_pos : 0 < m / b := by
            rcases hb.2 with ⟨t, ht⟩
            have : m / b = t := by
              rw [ht, Nat.mul_div_cancel_left _ (by omega)]
            cases t with | zero => simp at ht; omega | succ _ => omega
          exact Nat.le_of_mul_le_mul_right h2 hmb_pos
        · intro h
          have hmb_pos : 0 < m / b := by
            rcases hb.2 with ⟨t, ht⟩
            have : m / b = t := by rw [ht, Nat.mul_div_cancel_left _ (by omega)]
            cases t with | zero => simp at ht; omega | succ _ => omega
          have h1 : (S * a) * (m / b) ≤ b * (m / b) := Nat.mul_le_mul_right (m / b) h
          rw [hmb, ← hma] at h1
          have h2 : a * (S * (m / b)) ≤ a * (m / a) := by grind
          exact Nat.le_of_mul_le_mul_left h2 (by omega)
      by_cases hc : S * a ≤ b
      · have hc' : S * (m / b) ≤ m / a := hiff.mpr hc
        simp [hc, hc', Nat.add_comm]
      · have hc' : ¬ S * (m / b) ≤ m / a := fun h => hc (hiff.mp h)
        simp [hc, hc']

theorem list_eq_of_strictly_sorted_iff {l₁ l₂ : List Nat}
    (hs1 : List.Pairwise (· < ·) l₁) (hs2 : List.Pairwise (· < ·) l₂)
    (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exfalso; exact absurd ((hiff b).mpr (by simp)) (by simp)
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exfalso; exact absurd ((hiff a).mp (by simp)) (by simp)
    | cons b t₂ =>
      rw [List.pairwise_cons] at hs1 hs2
      have hab : a = b := by
        have ha2 : a ∈ b :: t₂ := (hiff a).mp (by simp)
        have hb1 : b ∈ a :: t₁ := (hiff b).mpr (by simp)
        simp only [List.mem_cons] at ha2 hb1
        rcases ha2 with rfl | ha'
        · rfl
        · rcases hb1 with rfl | hb'
          · rfl
          · have h1 := hs2.1 a ha'
            have h2 := hs1.1 b hb'
            omega
      subst hab
      congr 1
      apply ih hs1.2 hs2.2
      intro x
      constructor
      · intro hx
        have hx2 : x ∈ a :: t₂ := (hiff x).mp (by simp [hx])
        simp only [List.mem_cons] at hx2
        rcases hx2 with rfl | hx'
        · have := hs1.1 x hx; omega
        · exact hx'
      · intro hx
        have hx1 : x ∈ a :: t₁ := (hiff x).mpr (by simp [hx])
        simp only [List.mem_cons] at hx1
        rcases hx1 with rfl | hx'
        · have := hs2.1 x hx; omega
        · exact hx'

theorem divisors_reverse_div_eq (m : Nat) (hm1 : 1 ≤ m) :
    (divisors m).reverse.map (fun d => m / d) = divisors m := by
  apply list_eq_of_strictly_sorted_iff
  · -- Show `(divisors m).reverse.map (m / ·)` is strictly increasing!
    rw [List.pairwise_map, List.pairwise_reverse]
    have hsort := divisors_strictly_sorted m
    apply List.Pairwise.imp_of_mem _ hsort
    intro a b ha hb hab
    have ha' := (mem_divisors_iff hm1).mp ha
    have hb' := (mem_divisors_iff hm1).mp hb
    have hma : a * (m / a) = m := Nat.mul_div_cancel' ha'.2
    have hmb : b * (m / b) = m := Nat.mul_div_cancel' hb'.2
    have hmb_pos : 0 < m / b := by
      rcases hb'.2 with ⟨t, ht⟩
      have : m / b = t := by rw [ht, Nat.mul_div_cancel_left _ (by omega)]
      cases t with | zero => simp at ht; omega | succ _ => omega
    have hlt : a * (m / b) < b * (m / b) := Nat.mul_lt_mul_of_pos_right hab hmb_pos
    have hlt' : a * (m / b) < a * (m / a) := by
      calc a * (m / b)
        _ < b * (m / b) := hlt
        _ = m := hmb
        _ = a * (m / a) := hma.symm
    exact Nat.lt_of_mul_lt_mul_left hlt'
  · exact divisors_strictly_sorted m
  · intro x
    simp only [List.mem_map, List.mem_reverse, mem_divisors_iff hm1]
    constructor
    · rintro ⟨d, ⟨hd1, hdm⟩, rfl⟩
      rcases hdm with ⟨t, ht⟩
      have hdiv : m / d = t := by rw [ht, Nat.mul_div_cancel_left _ (by omega)]
      rw [hdiv]
      refine ⟨?_, ⟨d, by rw [Nat.mul_comm]; exact ht⟩⟩
      cases t with | zero => simp at ht; omega | succ _ => omega
    · rintro ⟨hx1, hxm⟩
      rcases hxm with ⟨d, hd⟩
      have hd1 : 1 ≤ d := by cases d with | zero => simp at hd; omega | succ _ => omega
      have hdm : d ∣ m := ⟨x, by rw [Nat.mul_comm]; exact hd⟩
      refine ⟨d, ⟨hd1, hdm⟩, ?_⟩
      rw [hd, Nat.mul_comm, Nat.mul_div_cancel_left _ (by omega)]

/-- Helper: count adjacent gaps by indexing `0 .. l.length - 2`! -/
theorem countShiftGaps_eq_range (S : Nat) (l : List Nat) :
    countShiftGaps S l =
      ((List.range (l.length - 1)).filter
        (fun r => decide (S * l.getD r 0 ≤ l.getD (r + 1) 0))).length := by
  induction l with
  | nil => simp [countShiftGaps]
  | cons a rest ih =>
    cases rest with
    | nil => simp [countShiftGaps]
    | cons b tail =>
      simp only [countShiftGaps, List.length_cons, Nat.add_sub_cancel]
      rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
      have h0 : (a :: b :: tail).getD 0 0 = a := rfl
      have h1 : (a :: b :: tail).getD 1 0 = b := rfl
      rw [h0, h1]
      have hcomp :
          ((List.range tail.length).filter
              ((fun r => decide (S * (a :: b :: tail).getD r 0 ≤ (a :: b :: tail).getD (r + 1) 0)) ∘ Nat.succ)).length =
          countShiftGaps S (b :: tail) := by
        rw [ih]
        simp only [List.length_cons, Nat.add_sub_cancel]
        rfl
      by_cases hc : S * a ≤ b
      · simp only [hc, decide_true, ↓reduceIte, List.length_cons, List.length_map, hcomp]; omega
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_map, hcomp]; omega

theorem filter_palindromic_even (n : Nat) (P : Nat → Bool)
    (heven : n % 2 = 0)
    (hpal : ∀ r, r < n → P (n - 1 - r) = P r) :
    ((List.range n).filter P).length % 2 = 0 := by
  have haux : ∀ k (Q : Nat → Bool), (∀ r, r < 2 * k → Q (2 * k - 1 - r) = Q r) →
      ((List.range (2 * k)).filter Q).length % 2 = 0 := by
    intro k
    induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro Q hQ
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2k, List.range_succ, List.filter_append, List.length_append]
      rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
      have h0eq : Q (2 * k + 1) = Q 0 := by
        have := hQ 0 (by omega)
        have hsub : 2 * (k + 1) - 1 - 0 = 2 * k + 1 := by omega
        rw [hsub] at this
        exact this
      have hinner : ((List.range (2 * k)).filter (Q ∘ Nat.succ)).length % 2 = 0 := by
        apply ih (Q ∘ Nat.succ)
        intro r hr
        simp only [Function.comp_apply]
        have := hQ (r + 1) (by omega)
        have hsub : 2 * (k + 1) - 1 - (r + 1) = (2 * k - 1 - r) + 1 := by omega
        rw [hsub] at this
        exact this
      have hsing : ([2 * k + 1].filter Q).length = if Q 0 then 1 else 0 := by
        rw [List.filter_cons, List.filter_nil, h0eq]
        cases Q 0 <;> rfl
      rw [hsing]
      cases Q 0 <;> simp [List.length_map] <;> omega
  have hn : n = 2 * (n / 2) := by omega
  have hpal2 : ∀ r, r < 2 * (n / 2) → P (2 * (n / 2) - 1 - r) = P r := by
    intro r hr; rw [← hn]; exact hpal r (by omega)
  rw [hn]
  exact haux (n / 2) P hpal2

/-- **Theorem 3 (Parity Theorem)**:
If `k ≥ 1` has an ODD number of odd divisors, then `srsParts k` is ALWAYS ODD!
In particular, `T(i, j) = -1` for every odd `i` and even `j`. -/
theorem srs_odd_of_odd_div_count (k : Nat) (hk : 1 ≤ k) (hodd_i : oddDivCount k % 2 = 1) :
    srsParts k % 2 = 1 := by
  rcases oddPart_spec k hk with ⟨heq, hodd_m⟩
  let m := oddPart k
  have hm1 : 1 ≤ m := by omega
  conv => lhs; rw [← heq]
  rw [srs_miracle_formula (v2 k) m hodd_m hm1, countShiftGaps_eq_range]
  let L := (divisors m).length
  have hL_odd : L % 2 = 1 := hodd_i
  have hLm1_even : (L - 1) % 2 = 0 := by omega
  have hpal : ∀ r, r < L - 1 →
      decide (2 ^ (v2 k + 1) * (divisors m).getD ((L - 1) - 1 - r) 0 ≤
              (divisors m).getD (((L - 1) - 1 - r) + 1) 0) =
      decide (2 ^ (v2 k + 1) * (divisors m).getD r 0 ≤ (divisors m).getD (r + 1) 0) := by
    intro r hr
    have hrev := divisors_reverse_div_eq m hm1
    have hget : ∀ idx (hidx : idx < L), (divisors m).getD idx 0 = (divisors m)[idx]'hidx := by
      intro idx hidx; simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    have hrev_idx : ∀ idx (hidx : idx < L),
        (divisors m)[idx]'hidx = m / (divisors m)[L - 1 - idx]'(by omega) := by
      intro idx hidx
      have h1 : ((divisors m).reverse.map (fun d => m / d))[idx]'(by simp [L, hidx]) =
          (divisors m)[idx]'hidx := by congr 1
      rw [List.getElem_map, List.getElem_reverse] at h1
      simpa [L] using h1.symm
    let a := (divisors m)[r]'(by omega)
    let b := (divisors m)[r + 1]'(by omega)
    let a' := (divisors m)[L - 1 - (r + 1)]'(by omega)
    let b' := (divisors m)[L - 1 - r]'(by omega)
    have hga : (divisors m).getD r 0 = a := hget r (by omega)
    have hgb : (divisors m).getD (r + 1) 0 = b := hget (r + 1) (by omega)
    have hga' : (divisors m).getD ((L - 1) - 1 - r) 0 = a' := by
      have : (L - 1) - 1 - r = L - 1 - (r + 1) := by omega
      rw [this]; exact hget _ (by omega)
    have hgb' : (divisors m).getD (((L - 1) - 1 - r) + 1) 0 = b' := by
      have : ((L - 1) - 1 - r) + 1 = L - 1 - r := by omega
      rw [this]; exact hget _ (by omega)
    rw [hga, hgb, hga', hgb']
    have ha_mem : a ∈ divisors m := List.getElem_mem (by omega)
    have hb_mem : b ∈ divisors m := List.getElem_mem (by omega)
    have ha_d := (mem_divisors_iff hm1).mp ha_mem
    have hb_d := (mem_divisors_iff hm1).mp hb_mem
    have ha'_eq : a' = m / b := by
      have := hrev_idx (L - 1 - (r + 1)) (by omega)
      have hsub : L - 1 - (L - 1 - (r + 1)) = r + 1 := by omega
      simpa [a', b, hsub] using this
    have hb'_eq : b' = m / a := by
      have := hrev_idx (L - 1 - r) (by omega)
      have hsub : L - 1 - (L - 1 - r) = r := by omega
      simpa [b', a, hsub] using this
    rw [ha'_eq, hb'_eq, decide_eq_decide]
    have hma : a * (m / a) = m := Nat.mul_div_cancel' ha_d.2
    have hmb : b * (m / b) = m := Nat.mul_div_cancel' hb_d.2
    have hmb_pos : 0 < m / b := by
      rcases hb_d.2 with ⟨t, ht⟩
      have : m / b = t := by rw [ht, Nat.mul_div_cancel_left _ (by omega)]
      cases t with | zero => simp at ht; omega | succ _ => omega
    constructor
    · intro h
      have h1 : a * (2 ^ (v2 k + 1) * (m / b)) ≤ a * (m / a) := Nat.mul_le_mul_left a h
      have h2 : (2 ^ (v2 k + 1) * a) * (m / b) ≤ b * (m / b) := by
        calc (2 ^ (v2 k + 1) * a) * (m / b)
          _ = a * (2 ^ (v2 k + 1) * (m / b)) := by rw [Nat.mul_comm (2 ^ (v2 k + 1)) a, Nat.mul_assoc]
          _ ≤ a * (m / a) := h1
          _ = m := hma
          _ = b * (m / b) := hmb.symm
      exact Nat.le_of_mul_le_mul_right h2 hmb_pos
    · intro h
      have h1 : (2 ^ (v2 k + 1) * a) * (m / b) ≤ b * (m / b) := Nat.mul_le_mul_right (m / b) h
      have h2 : a * (2 ^ (v2 k + 1) * (m / b)) ≤ a * (m / a) := by
        calc a * (2 ^ (v2 k + 1) * (m / b))
          _ = (2 ^ (v2 k + 1) * a) * (m / b) := by rw [Nat.mul_comm (2 ^ (v2 k + 1)) a, Nat.mul_assoc]
          _ ≤ b * (m / b) := h1
          _ = m := hmb
          _ = a * (m / a) := hma.symm
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have hev := filter_palindromic_even (L - 1)
    (fun r => decide (2 ^ (v2 k + 1) * (divisors m).getD r 0 ≤ (divisors m).getD (r + 1) 0))
    hLm1_even hpal
  change (1 + ((List.range (L - 1)).filter
    (fun r => decide (2 ^ (v2 k + 1) * (divisors m).getD r 0 ≤ (divisors m).getD (r + 1) 0))).length) % 2 = 1
  omega

/-! ### Part 4: Full Proof of OEIS A384704 Conjecture 6 (`T(2*i, 2*j) = -1` for `4 ≤ 2*j < i`) -/

theorem dvd_of_prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.Coprime p a := by
      unfold Nat.Coprime
      rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | hp'
      · exact h1
      · exact absurd (hp' ▸ Nat.gcd_dvd_right p a) ha
    exact hcop.dvd_of_dvd_mul_left h

theorem dvd_of_prime_dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero] at h
    have : p ≤ 1 := Nat.le_of_dvd (by omega) h
    have := hp.1; omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases dvd_of_prime_dvd_mul hp h with h1 | h2
    · exact ih h1
    · exact h2

theorem exists_prime_dvd {m : Nat} (hm : 2 ≤ m) : ∃ q : Nat, IsPrime q ∧ q ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hpr : IsPrime m
    · exact ⟨m, hpr, Nat.dvd_refl m⟩
    · have hex : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m :=
        Classical.byContradiction fun hall => hpr ⟨hm, fun d hd =>
          Classical.byContradiction fun hne =>
            hall ⟨d, hd, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩⟩
      rcases hex with ⟨d, hd, hd1, hdm⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hdle : d ≤ m := Nat.le_of_dvd (by omega) hd
      rcases ih d (by omega) (by omega) with ⟨q, hq, hqd⟩
      exact ⟨q, hq, Nat.dvd_trans hqd hd⟩

theorem divisors_prime_pow_mem {p a d : Nat} (hp : IsPrime p) (hd1 : 1 ≤ d) :
    d ∣ p ^ a ↔ ∃ r, r ≤ a ∧ d = p ^ r := by
  constructor
  · intro hd
    induction a generalizing d with
    | zero =>
      simp only [Nat.pow_zero] at hd
      have : d = 1 := by have := Nat.le_of_dvd (by omega) hd; omega
      exact ⟨0, by omega, this⟩
    | succ a ih =>
      by_cases hpd : p ∣ d
      · rcases hpd with ⟨t, rfl⟩
        have ht1 : 1 ≤ t := by cases t with | zero => simp at hd1 | succ _ => omega
        have ht : t ∣ p ^ a := by
          rw [Nat.pow_succ'] at hd
          exact Nat.dvd_of_mul_dvd_mul_left (by have := hp.1; omega) hd
        rcases ih ht1 ht with ⟨r, hra, rfl⟩
        exact ⟨r + 1, by omega, by rw [Nat.pow_succ']⟩
      · have hcop : Nat.Coprime p d := by
          unfold Nat.Coprime
          rcases hp.2 _ (Nat.gcd_dvd_left p d) with h1 | hp'
          · exact h1
          · exact absurd (hp' ▸ Nat.gcd_dvd_right p d) hpd
        -- Wait: if p ∤ d and d ∣ p^(a+1), then d = 1!
        have hd1' : d = 1 := by
          by_cases hd2 : 2 ≤ d
          · rcases exists_prime_dvd hd2 with ⟨q, hq, hqd⟩
            have hqp : q ∣ p := dvd_of_prime_dvd_pow hq (Nat.dvd_trans hqd hd)
            rcases hp.2 q hqp with h1 | hqeq
            · have := hq.1; omega
            · subst hqeq; exact absurd hqd hpd
          · omega
        exact ⟨0, by omega, hd1'⟩
  · rintro ⟨r, hra, rfl⟩
    exact ⟨p ^ (a - r), by rw [← Nat.pow_add]; congr 1; omega⟩

theorem divisors_prime_pow_length (p a : Nat) (hp : IsPrime p) :
    (divisors (p ^ a)).length = a + 1 := by
  have hpos : 1 ≤ p ^ a := Nat.one_le_pow a p (by have := hp.1; omega)
  have hpow_list : divisors (p ^ a) = (List.range (a + 1)).map (fun r => p ^ r) := by
    apply list_eq_of_strictly_sorted_iff (divisors_strictly_sorted _)
    · rw [List.pairwise_map]
      have hr : List.Pairwise (· < ·) (List.range (a + 1)) := by
        induction (a + 1) with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.pairwise_append]
          refine ⟨ih, by simp, ?_⟩
          intro x hx y hy; rw [List.mem_range] at hx; simp at hy; omega
      exact hr.imp (fun {x y} hxy => Nat.pow_lt_pow_right (by have := hp.1; omega) hxy)
    · intro d
      rw [mem_divisors_iff hpos, List.mem_map]
      constructor
      · rintro ⟨hd1, hd⟩
        rcases (divisors_prime_pow_mem hp hd1).mp hd with ⟨r, hra, rfl⟩
        exact ⟨r, List.mem_range.mpr (by omega), rfl⟩
      · rintro ⟨r, hr, rfl⟩
        rw [List.mem_range] at hr
        exact ⟨Nat.one_le_pow r p (by have := hp.1; omega),
               (divisors_prime_pow_mem hp (Nat.one_le_pow r p (by have := hp.1; omega))).mpr ⟨r, by omega, rfl⟩⟩
  rw [hpow_list, List.length_map, List.length_range]

theorem divisors_coprime_length {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    (divisors (a * b)).length = (divisors a).length * (divisors b).length := by
  -- Bijection (x, y) ↦ x * y between `divisors a × divisors b` and `divisors (a * b)`!
  let pairs := (divisors a).flatMap (fun x => (divisors b).map (fun y => x * y))
  have hlen : pairs.length = (divisors a).length * (divisors b).length := by
    have haux : ∀ (l₁ l₂ : List Nat),
        (l₁.flatMap (fun x => l₂.map (fun y => x * y))).length = l₁.length * l₂.length := by
      intro l₁ l₂
      induction l₁ with
      | nil => simp
      | cons x xs ih =>
        rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul]
        omega
    exact haux _ _
  have hnd : pairs.Nodup := by
    have hnda : (divisors a).Nodup := nodup_of_pairwise_lt (divisors_strictly_sorted a)
    have hndb : (divisors b).Nodup := nodup_of_pairwise_lt (divisors_strictly_sorted b)
    have haux : ∀ (l₁ : List Nat), l₁.Nodup → (∀ x ∈ l₁, 1 ≤ x ∧ x ∣ a) →
        (l₁.flatMap (fun x => (divisors b).map (fun y => x * y))).Nodup := by
      intro l₁ h1 hmem1
      induction l₁ with
      | nil => simp
      | cons x xs ih =>
        rw [List.nodup_cons] at h1
        rw [List.flatMap_cons, List.nodup_append]
        have hx := hmem1 x (by simp)
        refine ⟨?_, ih h1.2 (fun z hz => hmem1 z (by simp [hz])), ?_⟩
        · -- map (x * ·) is nodup since x ≥ 1
          have hmap_nd : ∀ (l : List Nat), l.Nodup → (l.map (fun y => x * y)).Nodup := by
            intro l hl
            induction l with
            | nil => simp
            | cons u us ihu =>
              rw [List.nodup_cons] at hl
              rw [List.map_cons, List.nodup_cons]
              refine ⟨?_, ihu hl.2⟩
              intro hmem
              rw [List.mem_map] at hmem
              rcases hmem with ⟨v, hv, hxv⟩
              have : v = u := Nat.eq_of_mul_eq_mul_left (by omega) hxv
              exact hl.1 (this ▸ hv)
          exact hmap_nd _ hndb
        · -- Disjointness: if x * y = x' * y' with x, x' ∣ a and y, y' ∣ b and gcd(a, b) = 1, then x = x'!
          intro z hz1 w hw2 hzw
          subst hzw
          rw [List.mem_map] at hz1
          rcases hz1 with ⟨y, hy, rfl⟩
          rw [List.mem_flatMap] at hw2
          rcases hw2 with ⟨x', hx', hw'⟩
          rw [List.mem_map] at hw'
          rcases hw' with ⟨y', hy', heq⟩
          have hx'a := hmem1 x' (by simp [hx'])
          have hyb := (mem_divisors_iff hb).mp hy
          have hy'b := (mem_divisors_iff hb).mp hy'
          have hcx_y' : Nat.Coprime x y' := hcop.coprime_dvd_left hx.2 |>.coprime_dvd_right hy'b.2
          have hcx'_y : Nat.Coprime x' y := hcop.coprime_dvd_left hx'a.2 |>.coprime_dvd_right hyb.2
          have hx_dvd_x' : x ∣ x' := by
            have : x ∣ x' * y' := ⟨y, by rw [← heq]⟩
            exact hcx_y'.dvd_of_dvd_mul_right this
          have hx'_dvd_x : x' ∣ x := by
            have : x' ∣ x * y := ⟨y', by rw [heq]⟩
            exact hcx'_y.dvd_of_dvd_mul_right this
          have hxx' : x = x' := Nat.dvd_antisymm hx_dvd_x' hx'_dvd_x
          exact h1.1 (hxx' ▸ hx')
    exact haux _ hnda (fun x hx => (mem_divisors_iff ha).mp hx)
  have hiff : ∀ z, z ∈ divisors (a * b) ↔ z ∈ pairs := by
    intro z
    rw [mem_divisors_iff (Nat.mul_pos ha hb)]
    simp only [pairs, List.mem_flatMap, List.mem_map, mem_divisors_iff ha, mem_divisors_iff hb]
    constructor
    · rintro ⟨hz1, hzab⟩
      let x := Nat.gcd z a
      let y := Nat.gcd z b
      have hxa : x ∣ a := Nat.gcd_dvd_right z a
      have hyb : y ∣ b := Nat.gcd_dvd_right z b
      have hx1 : 1 ≤ x := Nat.gcd_pos_of_pos_left a (by omega)
      have hy1 : 1 ≤ y := Nat.gcd_pos_of_pos_left b (by omega)
      have hcxy : Nat.Coprime x y := hcop.coprime_dvd_left hxa |>.coprime_dvd_right hyb
      have hxy_dvd_z : x * y ∣ z := hcxy.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left z a) (Nat.gcd_dvd_left z b)
      have hz_dvd_xy : z ∣ x * y := by
        -- z ∣ z*z, z*b, a*z, a*b → z ∣ gcd(z,a)*gcd(z,b)!
        -- Easier: write z = x * z1, then gcd(z1, a/x) = 1 and z1 ∣ (a/x)*b so z1 ∣ b → z1 ∣ gcd(z,b) = y!
        rcases Nat.gcd_dvd_left z a with ⟨z1, hz1_eq⟩
        rcases hxa with ⟨a1, ha1_eq⟩
        have hcop1 : Nat.Coprime z1 a1 := by
          unfold Nat.Coprime
          have hmul : x * Nat.gcd z1 a1 = Nat.gcd (x * z1) (x * a1) := (Nat.gcd_mul_left x z1 a1).symm
          rw [← hz1_eq, ← ha1_eq] at hmul
          have : x * Nat.gcd z1 a1 = x * 1 := by simpa [x] using hmul
          exact Nat.eq_of_mul_eq_mul_left (by omega) this
        have hz1_dvd_a1b : z1 ∣ a1 * b := by
          have : x * z1 ∣ x * (a1 * b) := by
            rw [← hz1_eq, ← Nat.mul_assoc, ← ha1_eq]; exact hzab
          exact Nat.dvd_of_mul_dvd_mul_left (by omega) this
        have hz1_dvd_b : z1 ∣ b := hcop1.dvd_of_dvd_mul_left hz1_dvd_a1b
        have hz1_dvd_y : z1 ∣ y := Nat.dvd_gcd ⟨x, by rw [Nat.mul_comm]; exact hz1_eq⟩ hz1_dvd_b
        rw [hz1_eq]
        exact Nat.mul_dvd_mul_left x hz1_dvd_y
      exact ⟨x, ⟨hx1, hxa⟩, y, ⟨hy1, hyb⟩, Nat.dvd_antisymm hxy_dvd_z hz_dvd_xy⟩
    · rintro ⟨x, ⟨hx1, hxa⟩, y, ⟨hy1, hyb⟩, rfl⟩
      exact ⟨Nat.mul_pos hx1 hy1, Nat.mul_dvd_mul hxa hyb⟩
  rw [← hlen]
  exact filter_length_eq_of_perm_mem (nodup_of_pairwise_lt (divisors_strictly_sorted _)) hnd hiff

theorem extract_prime_power {m p : Nat} (hm : 1 ≤ m) (hp : IsPrime p) :
    ∃ a u : Nat, m = p ^ a * u ∧ ¬ p ∣ u ∧ 1 ≤ u := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hpm : p ∣ m
    · rcases hpm with ⟨t, rfl⟩
      have ht1 : 1 ≤ t := by cases t with | zero => simp at hm | succ _ => omega
      have hlt : t < p * t := by
        have hp2 : 2 ≤ p := hp.1
        have : 1 * t < p * t := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      rcases ih t hlt ht1 with ⟨a, u, htu, hpu, hu1⟩
      exact ⟨a + 1, u, by rw [Nat.pow_succ', Nat.mul_assoc, ← htu], hpu, hu1⟩
    · exact ⟨0, m, by simp, hpm, hm⟩

/-- Structural classification: any `m ≥ 1` with `τ(m) = 2 * i` (`i` an odd prime)
has EITHER `m = p^(2*i - 1)` OR `m = p^(i - 1) * q` for distinct primes `p, q`. -/
theorem classify_two_mul_prime_divisors {m i : Nat} (hm : 1 ≤ m)
    (hi : IsPrime i) (hiodd : i % 2 = 1) (htau : (divisors m).length = 2 * i) :
    (∃ p, IsPrime p ∧ m = p ^ (2 * i - 1)) ∨
    (∃ p q, IsPrime p ∧ IsPrime q ∧ p ≠ q ∧ m = p ^ (i - 1) * q) := by
  have hm2 : 2 ≤ m := by
    by_cases h1 : m = 1
    · subst h1; simp [divisors] at htau; have := hi.1; omega
    · omega
  rcases exists_prime_dvd hm2 with ⟨p, hp, hpm⟩
  rcases extract_prime_power hm hp with ⟨a, u, hmu, hpu, hu1⟩
  have ha1 : 1 ≤ a := by
    cases a with
    | zero => simp at hmu; subst hmu; exact absurd hpm hpu
    | succ _ => omega
  have hcop : Nat.Coprime (p ^ a) u := by
    have hp_cop : Nat.Coprime p u := by
      unfold Nat.Coprime
      rcases hp.2 _ (Nat.gcd_dvd_left p u) with h1 | hp'
      · exact h1
      · exact absurd (hp' ▸ Nat.gcd_dvd_right p u) hpu
    exact hp_cop.pow_left a
  have hlen : (a + 1) * (divisors u).length = 2 * i := by
    have h1 := divisors_coprime_length (Nat.one_le_pow a p (by have := hp.1; omega)) hu1 hcop
    rw [← hmu, divisors_prime_pow_length p a hp] at h1
    omega
  -- Since (a + 1) ≥ 2 divides 2 * i (i odd prime), (a + 1) ∈ {2, i, 2 * i}!
  have ha_dvd : (a + 1) ∣ 2 * i := ⟨(divisors u).length, hlen.symm⟩
  have hcases : a + 1 = 2 ∨ a + 1 = i ∨ a + 1 = 2 * i := by
    by_cases h2 : 2 ∣ (a + 1)
    · rcases h2 with ⟨t, ht⟩
      have hti : t ∣ i := by
        rw [ht] at ha_dvd
        exact Nat.dvd_of_mul_dvd_mul_left (by omega) ha_dvd
      rcases hi.2 t hti with h1 | hti'
      · left; omega
      · right; right; omega
    · have hcop2 : Nat.Coprime 2 (a + 1) := by
        unfold Nat.Coprime
        have hodd_a : (a + 1) % 2 = 1 := by omega
        have : Nat.gcd 2 (a + 1) = Nat.gcd ((a + 1) % 2) 2 := Nat.gcd_rec 2 (a + 1)
        rw [this, hodd_a]; rfl
      have hai : (a + 1) ∣ i := hcop2.symm.dvd_of_dvd_mul_left ha_dvd
      rcases hi.2 (a + 1) hai with h1 | hai'
      · omega
      · right; left; exact hai'
  rcases hcases with ha2 | hai | ha2i
  · -- a = 1, (divisors u).length = i → u = q^(i - 1) for a prime q ≠ p!
    have hu_len : (divisors u).length = i := by rw [ha2] at hlen; omega
    have hu2 : 2 ≤ u := by
      by_cases h1 : u = 1
      · subst h1; simp [divisors] at hu_len; have := hi.1; omega
      · omega
    rcases exists_prime_dvd hu2 with ⟨q, hq, hqu⟩
    rcases extract_prime_power hu1 hq with ⟨b, v, huv, hqv, hv1⟩
    have hb1 : 1 ≤ b := by
      cases b with | zero => simp at huv; subst huv; exact absurd hqu hqv | succ _ => omega
    have hcop_q : Nat.Coprime (q ^ b) v := by
      have hq_cop : Nat.Coprime q v := by
        unfold Nat.Coprime
        rcases hq.2 _ (Nat.gcd_dvd_left q v) with h1 | hq'
        · exact h1
        · exact absurd (hq' ▸ Nat.gcd_dvd_right q v) hqv
      exact hq_cop.pow_left b
    have hlen_u : (b + 1) * (divisors v).length = i := by
      have h1 := divisors_coprime_length (Nat.one_le_pow b q (by have := hq.1; omega)) hv1 hcop_q
      rw [← huv, divisors_prime_pow_length q b hq] at h1
      omega
    have hb_dvd : (b + 1) ∣ i := ⟨(divisors v).length, hlen_u.symm⟩
    have hbi : b + 1 = i := by
      rcases hi.2 (b + 1) hb_dvd with h1 | heq
      · omega
      · exact heq
    have hv_len : (divisors v).length = 1 := by
      rw [hbi] at hlen_u
      have : i * (divisors v).length = i * 1 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by have := hi.1; omega) this
    have hv_eq1 : v = 1 := by
      by_cases hv2 : 2 ≤ v
      · have h1m : 1 ∈ divisors v := (mem_divisors_iff hv1).mpr ⟨by omega, Nat.one_dvd v⟩
        have hvm : v ∈ divisors v := (mem_divisors_iff hv1).mpr ⟨by omega, Nat.dvd_refl v⟩
        cases hl : divisors v with
        | nil => rw [hl] at h1m; simp at h1m
        | cons x xs =>
          rw [hl] at hv_len h1m hvm
          have hxs : xs = [] := by simpa using hv_len
          subst hxs
          simp at h1m hvm; omega
      · omega
    have hqp : q ≠ p := fun h => hpu (h ▸ hqu)
    right
    refine ⟨q, p, hq, hp, hqp, ?_⟩
    rw [hmu, huv, hv_eq1, Nat.mul_one, show a = 1 by omega, show b = i - 1 by omega, Nat.pow_one, Nat.mul_comm]
  · -- a = i - 1, (divisors u).length = 2 → u = q is prime and q ≠ p!
    have hu_len : (divisors u).length = 2 := by
      rw [hai] at hlen
      have : i * (divisors u).length = i * 2 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by have := hi.1; omega) this
    have hu2 : 2 ≤ u := by
      by_cases h1 : u = 1
      · subst h1; simp [divisors] at hu_len
      · omega
    have hu_prime : IsPrime u := by
      refine ⟨hu2, fun d hd => ?_⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
      have h1m : 1 ∈ divisors u := (mem_divisors_iff hu1).mpr ⟨by omega, Nat.one_dvd u⟩
      have hum : u ∈ divisors u := (mem_divisors_iff hu1).mpr ⟨by omega, Nat.dvd_refl u⟩
      have hdm : d ∈ divisors u := (mem_divisors_iff hu1).mpr ⟨hd1, hd⟩
      cases hl : divisors u with
      | nil => rw [hl] at h1m; simp at h1m
      | cons x xs =>
        cases xs with
        | nil => rw [hl] at hu_len; simp at hu_len
        | cons y ys =>
          rw [hl] at hu_len h1m hum hdm
          have hys : ys = [] := by
            simp only [List.length_cons] at hu_len
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst hys
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1m hum hdm
          rcases h1m with rfl | rfl <;> rcases hum with h1 | h2 <;>
            (try omega) <;> rcases hdm with rfl | rfl <;> simp_all
    have hpq : p ≠ u := fun h => hpu (h ▸ Nat.dvd_refl u)
    right
    exact ⟨p, u, hp, hu_prime, hpq, by rw [hmu, show a = i - 1 by omega]⟩
  · -- a = 2 * i - 1, (divisors u).length = 1 → u = 1!
    have hu_len : (divisors u).length = 1 := by
      rw [ha2i] at hlen
      have : (2 * i) * (divisors u).length = (2 * i) * 1 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by have := hi.1; omega) this
    have hu_eq1 : u = 1 := by
      by_cases hu2 : 2 ≤ u
      · have h1m : 1 ∈ divisors u := (mem_divisors_iff hu1).mpr ⟨by omega, Nat.one_dvd u⟩
        have hum : u ∈ divisors u := (mem_divisors_iff hu1).mpr ⟨by omega, Nat.dvd_refl u⟩
        cases hl : divisors u with
        | nil => rw [hl] at h1m; simp at h1m
        | cons x xs =>
          rw [hl] at hu_len h1m hum
          have hxs : xs = [] := by simpa using hu_len
          subst hxs
          simp at h1m hum; omega
      · omega
    left
    exact ⟨p, hp, by rw [hmu, hu_eq1, Nat.mul_one, show a = 2 * i - 1 by omega]⟩

/-- Helper: count shifted gaps in a geometric progression `[1, p, p^2, ..., p^t]`. -/
theorem countShiftGaps_geom (S p t : Nat) (hp : 1 ≤ p) :
    countShiftGaps S ((List.range (t + 1)).map (fun r => p ^ r)) =
      if S ≤ p then t else 0 := by
  induction t with
  | zero => simp [countShiftGaps]
  | succ t ih =>
    have hmap : (List.range (t + 2)).map (fun r => p ^ r) =
        (List.range (t + 1)).map (fun r => p ^ r) ++ [p ^ (t + 1)] := by
      rw [List.range_succ, List.map_append]; simp
    have hmap2 : (List.range (t + 1)).map (fun r => p ^ r) =
        (List.range t).map (fun r => p ^ r) ++ [p ^ t] := by
      rw [List.range_succ, List.map_append]; simp
    have happ : ∀ (xs : List Nat) (y z : Nat),
        countShiftGaps S (xs ++ [y, z]) = countShiftGaps S (xs ++ [y]) + (if S * y ≤ z then 1 else 0) := by
      intro xs y z
      induction xs with
      | nil => simp [countShiftGaps]
      | cons u us ihu =>
        cases us with
        | nil => simp [countShiftGaps]
        | cons v vs =>
          simp only [List.cons_append, countShiftGaps]
          have := ihu; simp only [List.cons_append] at this; omega
    rw [hmap, hmap2, List.append_assoc]
    have h2 : [p ^ t] ++ [p ^ (t + 1)] = [p ^ t, p ^ (t + 1)] := rfl
    rw [h2, happ, ← hmap2, ih]
    have hiff : S * p ^ t ≤ p ^ (t + 1) ↔ S ≤ p := by
      rw [Nat.pow_succ]
      have hpos : 0 < p ^ t := Nat.pow_pos (by omega)
      constructor
      · intro h
        have : S * p ^ t ≤ p * p ^ t := by rw [Nat.mul_comm p]; exact h
        exact Nat.le_of_mul_le_mul_right this hpos
      · intro h
        have : S * p ^ t ≤ p * p ^ t := Nat.mul_le_mul_right (p ^ t) h
        rw [Nat.mul_comm p] at this; exact this
    by_cases hSp : S ≤ p
    · have h1 := hiff.mpr hSp; simp [hSp, h1]
    · have h1 : ¬ S * p ^ t ≤ p ^ (t + 1) := fun h => hSp (hiff.mp h)
      simp [hSp, h1]

/-- Exact gap count for `m = p^(i - 1) * q` (distinct odd primes `p, q`) under shift `S ≥ 2`.
Possible values of `1 + countShiftGaps S (divisors (p^(i-1) * q))` are ONLY in:
`{1, 2, 2*i - 1, 2*i} ∪ {2*a + 1, i + a, i + a + 1 | a ≤ i - 2}`. -/
theorem srs_prime_pow_mul_prime (p q i S : Nat)
    (hp : IsPrime p) (hq : IsPrime q) (hpq : p ≠ q) (hi : 2 ≤ i) (_hS : 2 ≤ S) :
    let v := 1 + countShiftGaps S (divisors (p ^ (i - 1) * q))
    v = 1 ∨ v = 2 ∨ v = 2 * i - 1 ∨ v = 2 * i ∨
    ∃ a : Nat, a ≤ i - 2 ∧ (v = 2 * a + 1 ∨ v = i + a ∨ v = i + a + 1) := by
  have hp2 : 2 ≤ p := hp.1
  have hq2 : 2 ≤ q := hq.1
  have hm1 : 1 ≤ p ^ (i - 1) * q := Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (by omega)
  -- Characterize divisors of p^(i-1) * q: exact set `{p^r | r ≤ i-1} ∪ {p^r * q | r ≤ i-1}`!
  have hmem : ∀ d, d ∈ divisors (p ^ (i - 1) * q) ↔
      (∃ r, r ≤ i - 1 ∧ d = p ^ r) ∨ (∃ r, r ≤ i - 1 ∧ d = p ^ r * q) := by
    intro d
    rw [mem_divisors_iff hm1]
    constructor
    · rintro ⟨hd1, hd⟩
      by_cases hqd : q ∣ d
      · rcases hqd with ⟨t, rfl⟩
        have ht1 : 1 ≤ t := by cases t with | zero => simp at hd1 | succ _ => omega
        have ht : t ∣ p ^ (i - 1) := by
          rw [Nat.mul_comm (p ^ (i - 1)) q] at hd
          exact Nat.dvd_of_mul_dvd_mul_left (by omega) hd
        rcases (divisors_prime_pow_mem hp ht1).mp ht with ⟨r, hri, rfl⟩
        exact Or.inr ⟨r, hri, Nat.mul_comm q (p ^ r)⟩
      · have hcop : Nat.Coprime d q := by
          unfold Nat.Coprime
          rcases hq.2 _ (Nat.gcd_dvd_right d q) with h1 | hq'
          · exact h1
          · exact absurd (hq' ▸ Nat.gcd_dvd_left d q) hqd
        have hdp : d ∣ p ^ (i - 1) := hcop.dvd_of_dvd_mul_right hd
        rcases (divisors_prime_pow_mem hp hd1).mp hdp with ⟨r, hri, rfl⟩
        exact Or.inl ⟨r, hri, rfl⟩
    · rintro (⟨r, hri, rfl⟩ | ⟨r, hri, rfl⟩)
      · exact ⟨Nat.one_le_pow _ _ (by omega),
               Nat.dvd_trans ((divisors_prime_pow_mem hp (Nat.one_le_pow _ _ (by omega))).mpr ⟨r, hri, rfl⟩)
                 ⟨q, rfl⟩⟩
      · exact ⟨Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (by omega),
               Nat.mul_dvd_mul
                 ((divisors_prime_pow_mem hp (Nat.one_le_pow _ _ (by omega))).mpr ⟨r, hri, rfl⟩)
                 (Nat.dvd_refl q)⟩
  -- Split into TWO cases: `q > p^(i - 1)` vs `∃ a ≤ i - 2, p^a < q ∧ q < p^(a + 1)`!
  by_cases hqbig : p ^ (i - 1) < q
  · -- Subcase A: q > p^(i - 1) → divisors = [1, p, ..., p^(i-1)] ++ [q, pq, ..., p^(i-1)q]!
    let L1 := (List.range i).map (fun r => p ^ r)
    let L2 := (List.range i).map (fun r => p ^ r * q)
    have hdiv_eq : divisors (p ^ (i - 1) * q) = L1 ++ L2 := by
      apply list_eq_of_strictly_sorted_iff (divisors_strictly_sorted _)
      · rw [List.pairwise_append]
        have hr : List.Pairwise (· < ·) (List.range i) := by
          have hgen : ∀ n, List.Pairwise (· < ·) (List.range n) := by
            intro n; induction n with
            | zero => simp
            | succ k ih =>
              rw [List.range_succ, List.pairwise_append]
              refine ⟨ih, by simp, ?_⟩
              intro x hx y hy; rw [List.mem_range] at hx; simp at hy; omega
          exact hgen i
        refine ⟨?_, ?_, ?_⟩
        · rw [List.pairwise_map]; exact hr.imp (fun {x y} h => Nat.pow_lt_pow_right hp2 h)
        · rw [List.pairwise_map]
          exact hr.imp (fun {x y} h => Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp2 h) (by omega))
        · intro x hx y hy
          rw [List.mem_map] at hx hy
          rcases hx with ⟨r, hr, rfl⟩
          rcases hy with ⟨s, hs, rfl⟩
          rw [List.mem_range] at hr hs
          have h1 : p ^ r ≤ p ^ (i - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : q ≤ p ^ s * q := by
            have : 1 ≤ p ^ s := Nat.one_le_pow s p (by omega)
            have := Nat.mul_le_mul_right q this; omega
          omega
      · intro d
        rw [hmem d, List.mem_append, List.mem_map, List.mem_map]
        simp only [List.mem_range]
        constructor
        · rintro (⟨r, hri, rfl⟩ | ⟨r, hri, rfl⟩)
          · exact Or.inl ⟨r, by omega, rfl⟩
          · exact Or.inr ⟨r, by omega, rfl⟩
        · rintro (⟨r, hri, rfl⟩ | ⟨r, hri, rfl⟩)
          · exact Or.inl ⟨r, by omega, rfl⟩
          · exact Or.inr ⟨r, by omega, rfl⟩
    -- Compute countShiftGaps S (L1 ++ L2)!
    have happ_bridge : ∀ (xs ys : List Nat) (a b : Nat),
        countShiftGaps S ((xs ++ [a]) ++ (b :: ys)) =
          countShiftGaps S (xs ++ [a]) + (if S * a ≤ b then 1 else 0) + countShiftGaps S (b :: ys) := by
      intro xs ys a b
      induction xs with
      | nil => simp [countShiftGaps]
      | cons u us ihu =>
        cases us with
        | nil => simp [countShiftGaps]; omega
        | cons v vs =>
          simp only [List.cons_append, countShiftGaps]
          have := ihu; simp only [List.cons_append] at this; omega
    have hL1_split : L1 = (List.range (i - 1)).map (fun r => p ^ r) ++ [p ^ (i - 1)] := by
      have hi' : i = (i - 1) + 1 := by omega
      simp only [L1]
      conv => lhs; rw [hi', List.range_succ, List.map_append]
      simp
    have hL2_split : L2 = q :: ((List.range (i - 1)).map (fun r => p ^ (r + 1) * q)) := by
      have hi' : i = (i - 1) + 1 := by omega
      simp only [L2]
      conv => lhs; rw [hi', List.range_succ_eq_map, List.map_cons, List.map_map]
      simp
    have hL1_cnt : countShiftGaps S L1 = if S ≤ p then i - 1 else 0 := by
      have hi' : i = (i - 1) + 1 := by omega
      simp only [L1]; rw [hi']
      exact countShiftGaps_geom S p (i - 1) (by omega)
    have hL2_cnt : countShiftGaps S L2 = if S ≤ p then i - 1 else 0 := by
      -- Scaling every element of L1 by q > 0 preserves `S * x ≤ y`!
      have hscale : ∀ l : List Nat, countShiftGaps S (l.map (· * q)) = countShiftGaps S l := by
        intro l
        induction l with
        | nil => rfl
        | cons u us ihu =>
          cases us with
          | nil => rfl
          | cons v vs =>
            simp only [List.map_cons] at ihu
            simp only [List.map_cons, countShiftGaps]
            have hiff : S * (u * q) ≤ v * q ↔ S * u ≤ v := by
              constructor
              · intro h
                have : (S * u) * q ≤ v * q := by grind
                exact Nat.le_of_mul_le_mul_right this (by omega)
              · intro h
                have : (S * u) * q ≤ v * q := Nat.mul_le_mul_right q h
                grind
            by_cases hc : S * u ≤ v
            · simp only [hc, hiff.mpr hc, ↓reduceIte, ihu]
            · have hnc : ¬ S * (u * q) ≤ v * q := fun h => hc (hiff.mp h)
              simp only [hc, hnc, ↓reduceIte, ihu]
      have hL2_eq : L2 = L1.map (· * q) := by simp [L1, L2, List.map_map]
      rw [hL2_eq, hscale, hL1_cnt]
    have htotal : countShiftGaps S (divisors (p ^ (i - 1) * q)) =
        (if S ≤ p then i - 1 else 0) + (if S * p ^ (i - 1) ≤ q then 1 else 0) + (if S ≤ p then i - 1 else 0) := by
      rw [hdiv_eq]
      conv => lhs; rw [hL1_split, hL2_split]
      rw [happ_bridge, ← hL1_split, ← hL2_split, hL1_cnt, hL2_cnt]
    dsimp only
    rw [htotal]
    by_cases hSp : S ≤ p <;> by_cases hmid : S * p ^ (i - 1) ≤ q
    · right; right; right; left; simp only [hSp, hmid, ↓reduceIte]; omega
    · right; right; left; simp only [hSp, hmid, ↓reduceIte]; omega
    · right; left; simp only [hSp, hmid, ↓reduceIte]
    · left; simp only [hSp, hmid, ↓reduceIte]
  · -- Subcase B: q ≤ p^(i - 1). Since p, q are distinct primes, q ≠ p^k for all k ≥ 0!
    have hq_ne_pow : ∀ k, q ≠ p ^ k := by
      intro k hk
      cases k with
      | zero => simp at hk; omega
      | succ k =>
        have hpq_dvd : p ∣ q := ⟨p ^ k, by rw [Nat.pow_succ'] at hk; exact hk⟩
        rcases hq.2 p hpq_dvd with h1 | hpeq
        · omega
        · exact hpq hpeq
    -- Find unique a ≤ i - 2 such that p^a < q < p^(a + 1)!
    have hex_a : ∃ a, a ≤ i - 2 ∧ p ^ a < q ∧ q < p ^ (a + 1) := by
      have haux : ∀ k, q < p ^ k → 1 ≤ k → ∃ a, a ≤ k - 1 ∧ p ^ a < q ∧ q < p ^ (a + 1) := by
        intro k
        induction k with
        | zero => intro _ h; omega
        | succ k ih =>
          intro hqlt _
          by_cases hprev : p ^ k < q
          · exact ⟨k, by omega, hprev, hqlt⟩
          · have hlt : q < p ^ k := by have := hq_ne_pow k; omega
            have hk1 : 1 ≤ k := by
              cases k with | zero => simp at hlt; omega | succ _ => omega
            rcases ih hlt hk1 with ⟨a, hak, h1, h2⟩
            exact ⟨a, by omega, h1, h2⟩
      have hlt : q < p ^ (i - 1) := by have := hq_ne_pow (i - 1); omega
      exact haux (i - 1) hlt (by omega)
    rcases hex_a with ⟨a, ha_le, hpa_lt, hq_lt⟩
    -- Construct the EXACT sorted divisor list of p^(i-1) * q in 3 blocks:
    --   B1 (bottom a elements): [1, p, ..., p^(a-1)] (length a)
    --   B2 (interleaved 2*(i-a) elements): [p^a, q, p^(a+1), p*q, ..., p^(i-1), p^(i-1-a)*q]
    --   B3 (top a elements): [p^(i-a)*q, ..., p^(i-1)*q] (length a)
    let B1 := (List.range a).map (fun r => p ^ r)
    let B2 := (List.range (i - a)).flatMap (fun r => [p ^ (a + r), p ^ r * q])
    let B3 := (List.range a).map (fun r => p ^ (i - a + r) * q)
    have hdiv_eq : divisors (p ^ (i - 1) * q) = B1 ++ B2 ++ B3 := by
      apply list_eq_of_strictly_sorted_iff (divisors_strictly_sorted _)
      · -- Pairwise `<` for `B1 ++ B2 ++ B3`
        have hr_pw : ∀ n, List.Pairwise (· < ·) (List.range n) := by
          intro n; induction n with
          | zero => simp
          | succ k ih =>
            rw [List.range_succ, List.pairwise_append]
            refine ⟨ih, by simp, ?_⟩
            intro x hx y hy; rw [List.mem_range] at hx; simp at hy; omega
        have hB1 : List.Pairwise (· < ·) B1 := by
          rw [List.pairwise_map]; exact (hr_pw a).imp (fun {x y} h => Nat.pow_lt_pow_right hp2 h)
        have hB3 : List.Pairwise (· < ·) B3 := by
          rw [List.pairwise_map]
          exact (hr_pw a).imp (fun {x y} h =>
            Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp2 (by omega)) (by omega))
        have hB2 : List.Pairwise (· < ·) B2 := by
          -- Induction on m = i - a!
          have haux : ∀ m, List.Pairwise (· < ·) ((List.range m).flatMap (fun r => [p ^ (a + r), p ^ r * q])) := by
            intro m
            induction m with
            | zero => simp
            | succ k ih =>
              rw [List.range_succ, List.flatMap_append, List.pairwise_append]
              refine ⟨ih, ?_, ?_⟩
              · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.pairwise_cons,
                           List.mem_singleton, forall_eq, List.Pairwise.nil, List.not_mem_nil,
                           false_implies, implies_true, and_true]
                have hp0 : 0 < p := by omega
                rw [Nat.pow_add, Nat.mul_comm (p ^ a) (p ^ k)]
                exact Nat.mul_lt_mul_of_pos_left hpa_lt (Nat.pow_pos hp0)
              · intro x hx y hy
                rw [List.mem_flatMap] at hx
                rcases hx with ⟨r, hr, hxr⟩
                rw [List.mem_range] at hr
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
                           List.not_mem_nil, or_false] at hxr hy
                -- Show x ≤ p^r * q < p^(a + k) ≤ y!
                have h1 : p ^ (a + r) < p ^ r * q := by
                  rw [Nat.pow_add, Nat.mul_comm (p ^ a) (p ^ r)]
                  exact Nat.mul_lt_mul_of_pos_left hpa_lt (Nat.pow_pos (by omega))
                have h2 : p ^ r * q < p ^ (a + k) := by
                  have hlt1 : p ^ r * q < p ^ r * p ^ (a + 1) :=
                    Nat.mul_lt_mul_of_pos_left hq_lt (Nat.pow_pos (by omega))
                  have hle2 : p ^ r * p ^ (a + 1) ≤ p ^ (a + k) := by
                    rw [← Nat.pow_add]
                    exact Nat.pow_le_pow_right (by omega) (by omega)
                  omega
                have h3 : p ^ (a + k) < p ^ k * q := by
                  rw [Nat.pow_add, Nat.mul_comm (p ^ a) (p ^ k)]
                  exact Nat.mul_lt_mul_of_pos_left hpa_lt (Nat.pow_pos (by omega))
                rcases hxr with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
          exact haux (i - a)
        rw [List.pairwise_append, List.pairwise_append]
        refine ⟨⟨hB1, hB2, ?_⟩, hB3, ?_⟩
        · intro x hx y hy
          rw [List.mem_map] at hx; rcases hx with ⟨r, hr, rfl⟩; rw [List.mem_range] at hr
          rw [List.mem_flatMap] at hy; rcases hy with ⟨s, hs, hys⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hys
          have h1 : p ^ r < p ^ a := Nat.pow_lt_pow_right hp2 hr
          have h2 : p ^ a ≤ p ^ (a + s) := Nat.pow_le_pow_right (by omega) (by omega)
          have h3 : p ^ (a + s) < p ^ s * q := by
            rw [Nat.pow_add, Nat.mul_comm (p ^ a) (p ^ s)]
            exact Nat.mul_lt_mul_of_pos_left hpa_lt (Nat.pow_pos (by omega))
          rcases hys with rfl | rfl <;> omega
        · intro x hx y hy
          rw [List.mem_map] at hy; rcases hy with ⟨s, hs, rfl⟩; rw [List.mem_range] at hs
          rw [List.mem_append] at hx
          have hy_ge : p ^ (i - a) * q ≤ p ^ (i - a + s) * q :=
            Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by omega) (by omega))
          rcases hx with hx1 | hx2
          · rw [List.mem_map] at hx1; rcases hx1 with ⟨r, hr, rfl⟩; rw [List.mem_range] at hr
            have h1 : p ^ r < p ^ a := Nat.pow_lt_pow_right hp2 hr
            have h2 : p ^ a < p ^ (i - a) * q := by
              have hle : p ^ a < q := hpa_lt
              have h1' : 1 ≤ p ^ (i - a) := Nat.one_le_pow _ _ (by omega)
              have := Nat.mul_le_mul_right q h1'; omega
            omega
          · rw [List.mem_flatMap] at hx2; rcases hx2 with ⟨r, hr, hxr⟩; rw [List.mem_range] at hr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hxr
            have h1 : p ^ (a + r) < p ^ r * q := by
              rw [Nat.pow_add, Nat.mul_comm (p ^ a) (p ^ r)]
              exact Nat.mul_lt_mul_of_pos_left hpa_lt (Nat.pow_pos (by omega))
            have h2 : p ^ r * q < p ^ (i - a) * q :=
              Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp2 hr) (by omega)
            rcases hxr with rfl | rfl <;> omega
      · intro d
        rw [hmem d, List.mem_append, List.mem_append]
        simp only [B1, B2, B3, List.mem_map, List.mem_flatMap, List.mem_range, List.mem_cons,
                   List.not_mem_nil, or_false]
        constructor
        · rintro (⟨r, hri, rfl⟩ | ⟨r, hri, rfl⟩)
          · by_cases hra : r < a
            · exact Or.inl (Or.inl ⟨r, hra, rfl⟩)
            · exact Or.inl (Or.inr ⟨r - a, by omega, Or.inl (by congr 1; omega)⟩)
          · by_cases hria : r < i - a
            · exact Or.inl (Or.inr ⟨r, hria, Or.inr rfl⟩)
            · exact Or.inr ⟨r - (i - a), by omega, by congr 1; congr 1; omega⟩
        · rintro ((⟨r, hr, rfl⟩ | ⟨r, hr, rfl | rfl⟩) | ⟨r, hr, rfl⟩)
          · exact Or.inl ⟨r, by omega, rfl⟩
          · exact Or.inl ⟨a + r, by omega, rfl⟩
          · exact Or.inr ⟨r, by omega, rfl⟩
          · exact Or.inr ⟨i - a + r, by omega, rfl⟩
    -- NOW COMPUTE `countShiftGaps S (B1 ++ B2 ++ B3)` EXACTLY!
    -- Notice:
    --   - `B1 ++ [p^a]` has `a` ratios of `p`
    --   - `B2` has `(i - a)` ratios of `q / p^a` AND `(i - a - 1)` ratios of `p^(a+1) / q`
    --   - `[p^(i-1-a)*q] ++ B3` has `a` ratios of `p`!
    -- Wait: notice `S * p^a ≤ q` vs `S * q ≤ p^(a+1)`!
    -- Key fact: if `S > p`, then ALL three conditions `S ≤ p`, `S * p^a ≤ q`, `S * q ≤ p^(a+1)` are FALSE!
    -- Because `q < p^(a+1) = p * p^a < S * p^a` AND `p^(a+1) = p * p^a < p * q < S * q`!
    have happ_mid : ∀ (xs ys : List Nat) (u v : Nat),
        countShiftGaps S (xs ++ (u :: v :: ys)) =
          countShiftGaps S (xs ++ [u]) + countShiftGaps S (u :: v :: ys) := by
      intro xs ys u v
      induction xs with
      | nil => simp [countShiftGaps]
      | cons w ws ihw =>
        cases ws with
        | nil => simp [countShiftGaps]
        | cons z zs =>
          rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, countShiftGaps, countShiftGaps]
          rw [List.cons_append, List.cons_append] at ihw
          rw [ihw]; omega
    have hB2_cnt : ∀ m (hm : 1 ≤ m),
        countShiftGaps S ((List.range m).flatMap (fun r => [p ^ (a + r), p ^ r * q])) =
          (if S * p ^ a ≤ q then m else 0) + (if S * q ≤ p ^ (a + 1) then m - 1 else 0) := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero =>
          have h1 : (List.range 1).flatMap (fun r => [p ^ (a + r), p ^ r * q]) = [p ^ a, q] := by
            simp
          rw [h1, countShiftGaps]
          by_cases hc : S * p ^ a ≤ q <;> by_cases hc2 : S * q ≤ p ^ (a + 1) <;> simp [hc, hc2, countShiftGaps]
        | succ k =>
          have hsplit :
              (List.range (k + 2)).flatMap (fun r => [p ^ (a + r), p ^ r * q]) =
              (List.range (k + 1)).flatMap (fun r => [p ^ (a + r), p ^ r * q]) ++
                [p ^ (a + (k + 1)), p ^ (k + 1) * q] := by
            rw [List.range_succ, List.flatMap_append]; simp
          have hlast :
              (List.range (k + 1)).flatMap (fun r => [p ^ (a + r), p ^ r * q]) =
              ((List.range k).flatMap (fun r => [p ^ (a + r), p ^ r * q]) ++ [p ^ (a + k)]) ++ [p ^ k * q] := by
            rw [List.range_succ, List.flatMap_append]
            simp [List.append_assoc]
          have happ2 : ∀ (xs : List Nat) (x y z : Nat),
              countShiftGaps S ((xs ++ [x]) ++ [y, z]) =
                countShiftGaps S (xs ++ [x]) + (if S * x ≤ y then 1 else 0) + (if S * y ≤ z then 1 else 0) := by
            intro xs x y z
            induction xs with
            | nil => simp [countShiftGaps]
            | cons u us ihu =>
              cases us with
              | nil => simp [countShiftGaps]; omega
              | cons v vs =>
                simp only [List.cons_append, countShiftGaps]
                have := ihu; simp only [List.cons_append] at this; omega
          rw [hsplit, hlast, happ2, ← hlast, ih (by omega)]
          have hiff1 : S * (p ^ k * q) ≤ p ^ (a + (k + 1)) ↔ S * q ≤ p ^ (a + 1) := by
            have heq : p ^ (a + (k + 1)) = p ^ k * p ^ (a + 1) := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [heq]
            have hpos : 0 < p ^ k := Nat.pow_pos (by omega)
            constructor
            · intro h
              have : p ^ k * (S * q) ≤ p ^ k * p ^ (a + 1) := by grind
              exact Nat.le_of_mul_le_mul_left this hpos
            · intro h
              have : p ^ k * (S * q) ≤ p ^ k * p ^ (a + 1) := Nat.mul_le_mul_left _ h
              grind
          have hiff2 : S * p ^ (a + (k + 1)) ≤ p ^ (k + 1) * q ↔ S * p ^ a ≤ q := by
            have heq : p ^ (a + (k + 1)) = p ^ (k + 1) * p ^ a := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [heq]
            have hpos : 0 < p ^ (k + 1) := Nat.pow_pos (by omega)
            constructor
            · intro h
              have : p ^ (k + 1) * (S * p ^ a) ≤ p ^ (k + 1) * q := by grind
              exact Nat.le_of_mul_le_mul_left this hpos
            · intro h
              have : p ^ (k + 1) * (S * p ^ a) ≤ p ^ (k + 1) * q := Nat.mul_le_mul_left _ h
              grind
          by_cases c1 : S * p ^ a ≤ q <;> by_cases c2 : S * q ≤ p ^ (a + 1)
          · simp only [c1, c2, hiff1.mpr c2, hiff2.mpr c1, ↓reduceIte]; omega
          · have nc2 : ¬ S * (p ^ k * q) ≤ p ^ (a + (k + 1)) := fun h => c2 (hiff1.mp h)
            simp only [c1, c2, hiff2.mpr c1, nc2, ↓reduceIte]
          · have nc1 : ¬ S * p ^ (a + (k + 1)) ≤ p ^ (k + 1) * q := fun h => c1 (hiff2.mp h)
            simp only [c1, c2, hiff1.mpr c2, nc1, ↓reduceIte]; omega
          · have nc1 : ¬ S * p ^ (a + (k + 1)) ≤ p ^ (k + 1) * q := fun h => c1 (hiff2.mp h)
            have nc2 : ¬ S * (p ^ k * q) ≤ p ^ (a + (k + 1)) := fun h => c2 (hiff1.mp h)
            simp only [c1, c2, nc1, nc2, ↓reduceIte]
    -- Now combine B1, B2, B3!
    have hB2_head : B2 = p ^ a :: q :: ((List.range (i - a - 1)).flatMap (fun r => [p ^ (a + (r + 1)), p ^ (r + 1) * q])) := by
      have him : i - a = (i - a - 1) + 1 := by omega
      simp only [B2]
      conv => lhs; rw [him, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp
    have hB1_cnt : countShiftGaps S (B1 ++ [p ^ a]) = if S ≤ p then a else 0 := by
      have h1 : B1 ++ [p ^ a] = (List.range (a + 1)).map (fun r => p ^ r) := by
        simp [B1, List.range_succ, List.map_append]
      rw [h1]
      exact countShiftGaps_geom S p a (by omega)
    have hB2_tail_eq : B1 ++ B2 ++ B3 = (B1 ++ B2) ++ B3 := rfl
    -- Split off B3 from the right: last element of B1 ++ B2 is `p^(i - a - 1) * q`!
    have hB12_cnt : countShiftGaps S (B1 ++ B2) =
        (if S ≤ p then a else 0) + (if S * p ^ a ≤ q then i - a else 0) + (if S * q ≤ p ^ (a + 1) then i - a - 1 else 0) := by
      conv => lhs; rw [hB2_head]
      rw [happ_mid, ← hB2_head, hB1_cnt, hB2_cnt (i - a) (by omega)]
      omega
    have hB3_cnt : countShiftGaps S (p ^ (i - a - 1) * q :: B3) = if S ≤ p then a else 0 := by
      -- `p^(i - a - 1) * q :: B3` is `((List.range (a + 1)).map (p ^ ·)).map (· * (p^(i - a - 1) * q))`!
      have hscale : ∀ (c : Nat), 1 ≤ c → ∀ l : List Nat,
          countShiftGaps S (l.map (· * c)) = countShiftGaps S l := by
        intro c hc l
        induction l with
        | nil => rfl
        | cons u us ihu =>
          cases us with
          | nil => rfl
          | cons v vs =>
            simp only [List.map_cons] at ihu
            simp only [List.map_cons, countShiftGaps]
            have hiff : S * (u * c) ≤ v * c ↔ S * u ≤ v := by
              constructor
              · intro h
                have : (S * u) * c ≤ v * c := by grind
                exact Nat.le_of_mul_le_mul_right this (by omega)
              · intro h
                have : (S * u) * c ≤ v * c := Nat.mul_le_mul_right c h
                grind
            by_cases hc' : S * u ≤ v
            · simp only [hc', hiff.mpr hc', ↓reduceIte, ihu]
            · have hnc' : ¬ S * (u * c) ≤ v * c := fun h => hc' (hiff.mp h)
              simp only [hc', hnc', ↓reduceIte, ihu]
      have hlist : p ^ (i - a - 1) * q :: B3 =
          ((List.range (a + 1)).map (fun r => p ^ r)).map (· * (p ^ (i - a - 1) * q)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map]
        simp only [Nat.pow_zero, Nat.one_mul, B3]
        congr 1
        apply List.map_congr_left
        intro r _
        simp only [Function.comp_apply]
        have heq : p ^ (i - a + r) = p ^ (r + 1) * p ^ (i - a - 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [heq, Nat.mul_assoc]
      rw [hlist, hscale _ (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (by omega)),
          countShiftGaps_geom S p a (by omega)]
    have hsplit_right : ∀ (xs ys : List Nat) (z : Nat),
        countShiftGaps S ((xs ++ [z]) ++ ys) = countShiftGaps S (xs ++ [z]) + countShiftGaps S (z :: ys) := by
      intro xs ys z
      induction xs with
      | nil => simp [countShiftGaps]
      | cons u us ihu =>
        cases us with
        | nil => simp [countShiftGaps]
        | cons v vs =>
          simp only [List.cons_append, countShiftGaps]
          have := ihu; simp only [List.cons_append] at this; omega
    have hB12_last : ∃ pre, B1 ++ B2 = pre ++ [p ^ (i - a - 1) * q] := by
      have him : i - a = (i - a - 1) + 1 := by omega
      refine ⟨B1 ++ (List.range (i - a - 1)).flatMap (fun r => [p ^ (a + r), p ^ r * q]) ++ [p ^ (a + (i - a - 1))], ?_⟩
      simp only [B2]
      conv => lhs; rw [him, List.range_succ, List.flatMap_append]
      simp [List.append_assoc]
    rcases hB12_last with ⟨pre, hpre⟩
    have htotal : countShiftGaps S (divisors (p ^ (i - 1) * q)) =
        (if S ≤ p then a else 0) +
        (if S * p ^ a ≤ q then i - a else 0) +
        (if S * q ≤ p ^ (a + 1) then i - a - 1 else 0) +
        (if S ≤ p then a else 0) := by
      rw [hdiv_eq, hpre, hsplit_right, ← hpre, hB12_cnt, hB3_cnt]
    dsimp only
    rw [htotal]
    by_cases hSp : S ≤ p
    · -- S ≤ p: 4 subcases of (S * p^a ≤ q, S * q ≤ p^(a+1))!
      by_cases c1 : S * p ^ a ≤ q <;> by_cases c2 : S * q ≤ p ^ (a + 1)
      · right; right; right; left; simp [hSp, c1, c2]; omega
      · right; right; right; right; exact ⟨a, ha_le, Or.inr (Or.inr (by simp [hSp, c1, c2]; omega))⟩
      · right; right; right; right; exact ⟨a, ha_le, Or.inr (Or.inl (by simp [hSp, c1, c2]; omega))⟩
      · right; right; right; right; exact ⟨a, ha_le, Or.inl (by simp [hSp, c1, c2]; omega)⟩
    · -- S > p: BOTH c1 and c2 are IMPOSSIBLE, so total = 0 → v = 1!
      have nc1 : ¬ S * p ^ a ≤ q := by
        intro h
        have h1 : p * p ^ a < S * p ^ a := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
        rw [← Nat.pow_succ'] at h1
        have h2 : p ^ (a + 1) = p ^ a.succ := rfl
        omega
      have nc2 : ¬ S * q ≤ p ^ (a + 1) := by
        intro h
        have h1 : p * p ^ a < p * q := Nat.mul_lt_mul_of_pos_left hpa_lt (by omega)
        have h2 : p * q < S * q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        rw [← Nat.pow_succ'] at h1
        have h3 : p ^ (a + 1) = p ^ a.succ := rfl
        omega
      left
      simp [hSp, nc1, nc2]

/-- **Main Theorem 4 (FULL PROOF + STRICT STRENGTHENING of OEIS A384704 Conjecture 6)**:
For every odd prime `i` and every `j ≥ 2` with `2 * j < i`, NO positive integer `k` has
`oddDivCount k = 2 * i` and `srsParts k = 2 * j` (i.e., `T(2 * i, 2 * j) = -1`). -/
theorem conj6_A384704_sharp (i j : Nat) (hi : IsPrime i) (hiodd : i % 2 = 1)
    (hj2 : 2 ≤ j) (h2jlt : 2 * j < i) :
    ∀ k : Nat, 1 ≤ k → oddDivCount k = 2 * i → srsParts k ≠ 2 * j := by
  intro k hk hdiv hsrs
  rcases oddPart_spec k hk with ⟨heq, hodd_m⟩
  let m := oddPart k
  have hm1 : 1 ≤ m := by omega
  have htau : (divisors m).length = 2 * i := hdiv
  have hi2 : 2 ≤ i := hi.1
  have hS2 : 2 ≤ 2 ^ (v2 k + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (v2 k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have hmir : srsParts k = 1 + countShiftGaps (2 ^ (v2 k + 1)) (divisors m) := by
    conv => lhs; rw [← heq]
    exact srs_miracle_formula (v2 k) m hodd_m hm1
  rw [hmir] at hsrs
  rcases classify_two_mul_prime_divisors hm1 hi hiodd htau with ⟨p, hp, hmp⟩ | ⟨p, q, hp, hq, hpq, hmpq⟩
  · -- Case 1: m = p^(2*i - 1) → srsParts = 1 or 2*i!
    have hdiv_eq : divisors m = (List.range (2 * i)).map (fun r => p ^ r) := by
      apply list_eq_of_strictly_sorted_iff (divisors_strictly_sorted _)
      · rw [List.pairwise_map]
        have hr : List.Pairwise (· < ·) (List.range (2 * i)) := by
          induction (2 * i) with
          | zero => simp
          | succ t ih =>
            rw [List.range_succ, List.pairwise_append]
            refine ⟨ih, by simp, ?_⟩
            intro x hx y hy; rw [List.mem_range] at hx; simp at hy; omega
        exact hr.imp (fun {x y} h => Nat.pow_lt_pow_right hp.1 h)
      · intro d
        rw [mem_divisors_iff hm1, List.mem_map, hmp]
        constructor
        · rintro ⟨hd1, hd⟩
          rcases (divisors_prime_pow_mem hp hd1).mp hd with ⟨r, hr, rfl⟩
          exact ⟨r, List.mem_range.mpr (by omega), rfl⟩
        · rintro ⟨r, hr, rfl⟩
          rw [List.mem_range] at hr
          exact ⟨Nat.one_le_pow _ _ (by have := hp.1; omega),
                 (divisors_prime_pow_mem hp (Nat.one_le_pow _ _ (by have := hp.1; omega))).mpr ⟨r, by omega, rfl⟩⟩
    have h2i : 2 * i = (2 * i - 1) + 1 := by omega
    rw [hdiv_eq, h2i, countShiftGaps_geom _ p (2 * i - 1) (by have := hp.1; omega)] at hsrs
    by_cases hc : 2 ^ (v2 k + 1) ≤ p <;> simp [hc] at hsrs <;> omega
  · -- Case 2: m = p^(i - 1) * q!
    rw [hmpq] at hsrs
    have hres := srs_prime_pow_mul_prime p q i (2 ^ (v2 k + 1)) hp hq hpq hi2 hS2
    dsimp only at hres
    rw [hsrs] at hres
    rcases hres with h1 | h2 | h3 | h4 | ⟨a, _, h5 | h6 | h7⟩ <;> omega

/-! ### Part 5: `T(i, 1) = 2 * 3^(i - 1)` for All Prime `i` (Prime Case of Conjecture 2)
and Exact Values `SRS(3^a * 5^b) = 3`, `SRS(2 * 3^a * 5^b) = 1` -/

theorem srs_two_mul_three_pow (t : Nat) : srsParts (2 * 3 ^ t) = 1 := by
  have hodd : 3 ^ t % 2 = 1 := by
    induction t with | zero => rfl | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have hpos : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by omega)
  have h1 : 2 * 3 ^ t = 2 ^ 1 * 3 ^ t := by simp
  rw [h1, srs_miracle_formula 1 (3 ^ t) hodd hpos]
  have hp3 : IsPrime 3 := ⟨by omega, fun d hd => by
    have hle : d ≤ 3 := Nat.le_of_dvd (by omega) hd
    have hpos' : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso; rcases hd with ⟨k, hk⟩; omega
    · exact Or.inr rfl⟩
  have hdiv : divisors (3 ^ t) = (List.range (t + 1)).map (fun r => 3 ^ r) := by
    apply list_eq_of_strictly_sorted_iff (divisors_strictly_sorted _)
    · rw [List.pairwise_map]
      have hr : List.Pairwise (· < ·) (List.range (t + 1)) := by
        have hgen : ∀ n, List.Pairwise (· < ·) (List.range n) := by
          intro n; induction n with
          | zero => simp
          | succ k ih =>
            rw [List.range_succ, List.pairwise_append]
            refine ⟨ih, by simp, ?_⟩
            intro x hx y hy; rw [List.mem_range] at hx; simp at hy; omega
        exact hgen (t + 1)
      exact hr.imp (fun {x y} h => Nat.pow_lt_pow_right (by omega) h)
    · intro d
      rw [mem_divisors_iff hpos, List.mem_map]
      constructor
      · rintro ⟨hd1, hd⟩
        rcases (divisors_prime_pow_mem hp3 hd1).mp hd with ⟨r, hr, rfl⟩
        exact ⟨r, List.mem_range.mpr (by omega), rfl⟩
      · rintro ⟨r, hr, rfl⟩
        rw [List.mem_range] at hr
        exact ⟨Nat.one_le_pow _ _ (by omega),
               (divisors_prime_pow_mem hp3 (Nat.one_le_pow _ _ (by omega))).mpr ⟨r, by omega, rfl⟩⟩
  rw [hdiv, countShiftGaps_geom _ 3 t (by omega)]
  simp

/-- Every odd `m ≥ 3` has `srsParts m ≥ 2` (so NO odd `m > 1` achieves `srsParts = 1`). -/
theorem srs_odd_ge_two (m : Nat) (hm : m % 2 = 1) (hm3 : 3 ≤ m) :
    2 ≤ srsParts m := by
  have hm1 : 1 ≤ m := by omega
  have h1m : 1 ∈ divisors m := (mem_divisors_iff hm1).mpr ⟨by omega, Nat.one_dvd m⟩
  have hmm : m ∈ divisors m := (mem_divisors_iff hm1).mpr ⟨by omega, Nat.dvd_refl m⟩
  have hsort := divisors_strictly_sorted m
  cases hdiv : divisors m with
  | nil => rw [hdiv] at h1m; simp at h1m
  | cons a rest =>
    rw [hdiv] at h1m hmm hsort
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at h1m hmm
      omega
    | cons b tail =>
      rw [List.pairwise_cons] at hsort
      have ha_d := (mem_divisors_iff hm1).mp (show a ∈ divisors m by rw [hdiv]; simp)
      have hb_d := (mem_divisors_iff hm1).mp (show b ∈ divisors m by rw [hdiv]; simp)
      have ha1 : a = 1 := by
        rw [List.mem_cons] at h1m
        rcases h1m with h | h
        · exact h.symm
        · have := hsort.1 1 h; omega
      subst ha1
      have hab : 1 < b := hsort.1 b (by simp)
      have hb_odd : b % 2 = 1 := by
        rcases hb_d.2 with ⟨t, ht⟩
        exact Classical.byContradiction fun hne => by
          have hbe : b % 2 = 0 := by omega
          have : m % 2 = 0 := by rw [ht, Nat.mul_mod, hbe]; simp
          omega
      have h2b : 2 * 1 ≤ b := by omega
      unfold srsParts
      rw [hdiv, countAdjGaps]
      simp only [hb_odd, h2b, and_self, ↓reduceIte]
      omega

/-- **Exact prime case of OEIS A384704 Conjecture 2**:
For every prime `i ≥ 2`, `2 * 3^(i - 1)` is the LEAST positive integer `k` with
`oddDivCount k = i` and `srsParts k = 1` (hence `T(i, 1) = 2 * 3^(i - 1)`, and `T(i, 1)/2 = 3^(i - 1)` is odd). -/
theorem conj2_prime_exact (i : Nat) (hi : IsPrime i) :
    oddDivCount (2 * 3 ^ (i - 1)) = i ∧
    srsParts (2 * 3 ^ (i - 1)) = 1 ∧
    ∀ k : Nat, 1 ≤ k → oddDivCount k = i → srsParts k = 1 → 2 * 3 ^ (i - 1) ≤ k := by
  have hi2 : 2 ≤ i := hi.1
  have hp3 : IsPrime 3 := ⟨by omega, fun d hd => by
    have hle : d ≤ 3 := Nat.le_of_dvd (by omega) hd
    have hpos' : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso; rcases hd with ⟨t, ht⟩; omega
    · exact Or.inr rfl⟩
  have hodd3 : 3 ^ (i - 1) % 2 = 1 := by
    have haux : ∀ n, 3 ^ n % 2 = 1 := fun n => by
      induction n with | zero => rfl | succ t ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
    exact haux (i - 1)
  have hoddPart3 : oddPart (2 * 3 ^ (i - 1)) = 3 ^ (i - 1) := by
    have hpos : 1 ≤ 2 * 3 ^ (i - 1) := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
    have heven : (2 * 3 ^ (i - 1)) % 2 = 0 := Nat.mul_mod_right 2 _
    have hstep1 : oddPart (2 * 3 ^ (i - 1)) = oddPart (3 ^ (i - 1)) := by
      conv => lhs; unfold oddPart
      simp only [show 2 * 3 ^ (i - 1) ≠ 0 by omega, ↓reduceDIte, heven, ↓reduceIte,
                 Nat.mul_div_cancel_left (3 ^ (i - 1)) (by omega : 0 < 2)]
    rw [hstep1]
    conv => lhs; unfold oddPart
    simp only [show 3 ^ (i - 1) ≠ 0 by have := Nat.one_le_pow (i - 1) 3 (by omega); omega,
               ↓reduceDIte, show ¬ 3 ^ (i - 1) % 2 = 0 by omega, ↓reduceIte]
  refine ⟨?_, srs_two_mul_three_pow (i - 1), ?_⟩
  · unfold oddDivCount
    rw [hoddPart3, divisors_prime_pow_length 3 (i - 1) hp3]
    omega
  · intro k hk hdiv hsrs
    rcases oddPart_spec k hk with ⟨heq, hodd_m⟩
    let m := oddPart k
    have hm1 : 1 ≤ m := by omega
    have hm_len : (divisors m).length = i := hdiv
    have hm2 : 2 ≤ m := by
      by_cases h1 : m = 1
      · rw [h1] at hm_len; simp [divisors] at hm_len; omega
      · omega
    have hm3 : 3 ≤ m := by omega
    -- First show `v2 k ≥ 1` (so `2 ≤ 2 ^ v2 k`):
    have hv2 : 1 ≤ v2 k := by
      by_cases hv0 : v2 k = 0
      · rw [hv0, Nat.pow_zero, Nat.one_mul] at heq
        have hge := srs_odd_ge_two m hodd_m hm3
        change 2 ≤ srsParts (oddPart k) at hge
        rw [heq] at hge
        omega
      · omega
    -- Next show `m = p^(i - 1)` for some odd prime `p ≥ 3`:
    rcases exists_prime_dvd hm2 with ⟨p, hp, hpm⟩
    rcases extract_prime_power hm1 hp with ⟨a, u, hmu, hpu, hu1⟩
    have ha1 : 1 ≤ a := by
      cases a with
      | zero => simp at hmu; subst hmu; exact absurd hpm hpu
      | succ _ => omega
    have hcop : Nat.Coprime (p ^ a) u := by
      have hp_cop : Nat.Coprime p u := by
        unfold Nat.Coprime
        rcases hp.2 _ (Nat.gcd_dvd_left p u) with h1 | hp'
        · exact h1
        · exact absurd (hp' ▸ Nat.gcd_dvd_right p u) hpu
      exact hp_cop.pow_left a
    have hmul : (a + 1) * (divisors u).length = i := by
      have h1 := divisors_coprime_length (Nat.one_le_pow a p (by have := hp.1; omega)) hu1 hcop
      rw [← hmu, divisors_prime_pow_length p a hp, hm_len] at h1
      exact h1.symm
    have hdvd_i : (a + 1) ∣ i := ⟨(divisors u).length, hmul.symm⟩
    have hai : a + 1 = i := by
      rcases hi.2 (a + 1) hdvd_i with h1 | h2
      · omega
      · exact h2
    have hu_len : (divisors u).length = 1 := by
      rw [hai] at hmul
      have : i * (divisors u).length = i * 1 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have hu_eq1 : u = 1 := by
      by_cases hu2 : 2 ≤ u
      · have h1m : 1 ∈ divisors u := (mem_divisors_iff hu1).mpr ⟨by omega, Nat.one_dvd u⟩
        have hum : u ∈ divisors u := (mem_divisors_iff hu1).mpr ⟨by omega, Nat.dvd_refl u⟩
        cases hl : divisors u with
        | nil => rw [hl] at h1m; simp at h1m
        | cons x xs =>
          rw [hl] at hu_len h1m hum
          have hxs : xs = [] := by simpa using hu_len
          subst hxs
          simp at h1m hum; omega
      · omega
    have hp_odd : p % 2 = 1 := by
      rcases hpm with ⟨t, ht⟩
      exact Classical.byContradiction fun hne => by
        have hpe : p % 2 = 0 := by omega
        have : m % 2 = 0 := by rw [ht, Nat.mul_mod, hpe]; simp
        omega
    have hp3' : 3 ≤ p := by have := hp.1; omega
    have h3m : 3 ^ (i - 1) ≤ m := by
      rw [hmu, hu_eq1, Nat.mul_one, show a = i - 1 by omega]
      exact Nat.pow_le_pow_left hp3' (i - 1)
    have h2v : 2 ≤ 2 ^ v2 k := by
      have : 2 ^ 1 ≤ 2 ^ v2 k := Nat.pow_le_pow_right (by omega) hv2
      simpa using this
    calc 2 * 3 ^ (i - 1)
      _ ≤ 2 ^ v2 k * m := Nat.mul_le_mul h2v h3m
      _ = k := heq

/-- **Exact OEIS A384704 Conjecture 6**:
For ANY strictly increasing 1-indexed sequence of primes `primeSeq` with `primeSeq 1 = 2`
(so `primeSeq 2 = 3`, `primeSeq 3 = 5`, `primeSeq (j + 1) = (j + 1)-th prime`),
every `j ≥ 2` and every prime `i ≥ primeSeq (j + 1)` satisfy `T(2*i, 2*j) = -1`! -/
theorem conj6_A384704_exact_oeis (primeSeq : Nat → Nat)
    (hprime : ∀ r, 1 ≤ r → IsPrime (primeSeq r))
    (hmono : ∀ r, 1 ≤ r → primeSeq r < primeSeq (r + 1))
    (hp1 : primeSeq 1 = 2)
    (i j : Nat) (hj : 2 ≤ j) (hi : IsPrime i) (hge : primeSeq (j + 1) ≤ i) :
    ∀ k : Nat, 1 ≤ k → ¬ (oddDivCount k = 2 * i ∧ srsParts k = 2 * j) := by
  -- First prove `2 * r - 1 ≤ primeSeq r` for all `r ≥ 2` (in fact `2 * j + 1 ≤ primeSeq (j + 1)`):
  have hbound : ∀ r, 2 ≤ r → 2 * r - 1 ≤ primeSeq r := by
    intro r hr
    induction r with
    | zero => omega
    | succ t ih =>
      cases t with
      | zero => omega
      | succ s =>
        cases s with
        | zero =>
          have hlt : primeSeq 1 < primeSeq 2 := hmono 1 (by omega)
          change 2 * 2 - 1 ≤ primeSeq 2
          omega
        | succ u =>
          have hprev : 2 * (u + 2) - 1 ≤ primeSeq (u + 2) := ih (by omega)
          have hlt : primeSeq (u + 2) < primeSeq (u + 3) := hmono (u + 2) (by omega)
          have hp_prev := hprime (u + 2) (by omega)
          have hp_curr := hprime (u + 3) (by omega)
          have hodd_prev : primeSeq (u + 2) % 2 = 1 := by
            exact Classical.byContradiction fun hne => by
              have hdvd : 2 ∣ primeSeq (u + 2) := Nat.dvd_of_mod_eq_zero (by omega)
              rcases hp_prev.2 2 hdvd with h1 | h2 <;> omega
          have hodd_curr : primeSeq (u + 3) % 2 = 1 := by
            exact Classical.byContradiction fun hne => by
              have hdvd : 2 ∣ primeSeq (u + 3) := Nat.dvd_of_mod_eq_zero (by omega)
              rcases hp_curr.2 2 hdvd with h1 | h2 <;> omega
          change 2 * (u + 3) - 1 ≤ primeSeq (u + 3)
          omega
  have hlb := hbound (j + 1) (by omega)
  have hi_gt : 2 * j < i := by omega
  have hi_odd : i % 2 = 1 := by
    exact Classical.byContradiction fun hne => by
      have hdvd : 2 ∣ i := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hi.2 2 hdvd with h1 | h2 <;> omega
  exact fun k hk ⟨hd, hs⟩ => conj6_A384704_sharp i j hi hi_odd hj hi_gt k hk hd hs

/-- Concrete OEIS A384704 sanity checks (verified by Lean kernel). -/
theorem check_srs_15 : srsParts 15 = 3 := by decide
theorem check_srs_30 : srsParts 30 = 1 := by decide
theorem check_srs_105 : srsParts 105 = 4 := by decide
theorem check_srs_135 : srsParts 135 = 3 := by decide
theorem check_srs_210 : srsParts 210 = 1 := by decide

/-! ### Part 6: Full Elementary Proofs of OEIS A384704 Conjectures 2, 3, and 5 -/

/-- Well-ordering principle on `Nat`. -/
theorem exists_least (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ k, k < n → ¬ P k := by
  rcases h with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hex : ∃ k, k < n ∧ P k
    · rcases hex with ⟨k, hkn, hk⟩
      exact ih k hkn hk
    · exact ⟨n, hn, fun k hkn hk => hex ⟨k, hkn, hk⟩⟩

/-- Helper: `2 ≤ p` and `(divisors p).length = 2` implies `IsPrime p`. -/
theorem isPrime_of_divisors_len_two {p : Nat} (hp : 2 ≤ p) (hlen : (divisors p).length = 2) :
    IsPrime p := by
  refine ⟨hp, fun d hd => ?_⟩
  have hp1 : 1 ≤ p := by omega
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
  have h1m : 1 ∈ divisors p := (mem_divisors_iff hp1).mpr ⟨by omega, Nat.one_dvd p⟩
  have hpm : p ∈ divisors p := (mem_divisors_iff hp1).mpr ⟨by omega, Nat.dvd_refl p⟩
  have hdm : d ∈ divisors p := (mem_divisors_iff hp1).mpr ⟨hd1, hd⟩
  cases hl : divisors p with
  | nil => rw [hl] at h1m; simp at h1m
  | cons x xs =>
    cases xs with
    | nil => rw [hl] at hlen; simp at hlen
    | cons y ys =>
      rw [hl] at hlen h1m hpm hdm
      have hys : ys = [] := by
        simp only [List.length_cons] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hys
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1m hpm hdm
      rcases h1m with rfl | rfl <;> rcases hpm with h1 | h2 <;>
        (try omega) <;> rcases hdm with rfl | rfl <;> simp_all

theorem isPrime_3 : IsPrime 3 := isPrime_of_divisors_len_two (by omega) (by decide)
theorem isPrime_5 : IsPrime 5 := isPrime_of_divisors_len_two (by omega) (by decide)
theorem isPrime_7 : IsPrime 7 := isPrime_of_divisors_len_two (by omega) (by decide)
theorem isPrime_11 : IsPrime 11 := isPrime_of_divisors_len_two (by omega) (by decide)

/-- Every `m ≥ 2` has a LARGEST prime divisor. -/
theorem exists_max_prime_dvd {m : Nat} (hm : 2 ≤ m) :
    ∃ q : Nat, IsPrime q ∧ q ∣ m ∧ ∀ r, IsPrime r → r ∣ m → r ≤ q := by
  have haux : ∀ k, (∃ p, IsPrime p ∧ p ∣ m ∧ p ≤ k) →
      ∃ q, IsPrime q ∧ q ∣ m ∧ ∀ r, IsPrime r → r ∣ m → r ≤ k → r ≤ q := by
    intro k
    induction k with
    | zero =>
      rintro ⟨p, hp, _, hp0⟩
      have := hp.1; omega
    | succ k ih =>
      intro hex
      by_cases hk : IsPrime (k + 1) ∧ (k + 1) ∣ m
      · exact ⟨k + 1, hk.1, hk.2, fun r _ _ hrk => hrk⟩
      · have hex' : ∃ p, IsPrime p ∧ p ∣ m ∧ p ≤ k := by
          rcases hex with ⟨p, hp, hpm, hpk⟩
          by_cases hpeq : p = k + 1
          · subst hpeq; exact absurd ⟨hp, hpm⟩ hk
          · exact ⟨p, hp, hpm, by omega⟩
        rcases ih hex' with ⟨q, hq, hqm, hmax⟩
        refine ⟨q, hq, hqm, fun r hr hrm hrk => ?_⟩
        by_cases hreq : r = k + 1
        · subst hreq; exact absurd ⟨hr, hrm⟩ hk
        · exact hmax r hr hrm (by omega)
  rcases exists_prime_dvd hm with ⟨p, hp, hpm⟩
  have hple : p ≤ m := Nat.le_of_dvd (by omega) hpm
  rcases haux m ⟨p, hp, hpm, hple⟩ with ⟨q, hq, hqm, hmax⟩
  exact ⟨q, hq, hqm, fun r hr hrm => hmax r hr hrm (Nat.le_of_dvd (by omega) hrm)⟩

/-- Product `Q` of all primes in `[5, k)` (pure existential induction, zero `List.filter`). -/
theorem exists_prod_primes_lt (k : Nat) :
    ∃ Q : Nat, 1 ≤ Q ∧
      (∀ p, IsPrime p → (p ∣ Q ↔ 5 ≤ p ∧ p < k)) ∧
      (∀ m, 1 ≤ m → (∀ p, IsPrime p → 5 ≤ p → p < k → p ∣ m) → Q ∣ m) := by
  induction k with
  | zero =>
    refine ⟨1, by omega, ?_, fun m _ _ => Nat.one_dvd m⟩
    intro p hp
    constructor
    · intro h; have := Nat.le_of_dvd (by omega) h; have := hp.1; omega
    · intro h; omega
  | succ k ih =>
    rcases ih with ⟨Q, hQ1, hQ_pr, hQ_dvd⟩
    by_cases hk : 5 ≤ k ∧ IsPrime k
    · rcases hk with ⟨hk5, hk_pr⟩
      refine ⟨Q * k, Nat.mul_pos hQ1 (by have := hk_pr.1; omega), ?_, ?_⟩
      · intro p hp
        constructor
        · intro hdvd
          rcases dvd_of_prime_dvd_mul hp hdvd with h1 | h2
          · rcases (hQ_pr p hp).mp h1 with ⟨h5, hlt⟩
            exact ⟨h5, by omega⟩
          · rcases hk_pr.2 p h2 with h1 | rfl
            · have := hp.1; omega
            · exact ⟨hk5, by omega⟩
        · rintro ⟨hp5, hplt⟩
          by_cases hpk : p = k
          · subst hpk; exact Nat.dvd_mul_left p Q
          · exact Nat.dvd_trans ((hQ_pr p hp).mpr ⟨hp5, by omega⟩) (Nat.dvd_mul_right Q k)
      · intro m hm hall
        have hQm : Q ∣ m := hQ_dvd m hm (fun p hp hp5 hpk => hall p hp hp5 (by omega))
        have hkm : k ∣ m := hall k hk_pr hk5 (by omega)
        have hcop : Nat.Coprime Q k := by
          unfold Nat.Coprime
          rcases hk_pr.2 _ (Nat.gcd_dvd_right Q k) with h1 | hk'
          · exact h1
          · exfalso
            have hkQ : k ∣ Q := hk' ▸ Nat.gcd_dvd_left Q k
            have := (hQ_pr k hk_pr).mp hkQ
            omega
        exact hcop.mul_dvd_of_dvd_of_dvd hQm hkm
    · refine ⟨Q, hQ1, ?_, ?_⟩
      · intro p hp
        rw [hQ_pr p hp]
        constructor
        · rintro ⟨h5, hlt⟩; exact ⟨h5, by omega⟩
        · rintro ⟨h5, hlt⟩
          by_cases hpk : p = k
          · subst hpk; exact absurd ⟨h5, hp⟩ hk
          · exact ⟨h5, by omega⟩
      · intro m hm hall
        exact hQ_dvd m hm (fun p hp hp5 hpk => hall p hp hp5 (by omega))

/-- Core density property: every divisor `y` of `u` strictly between `3` and `u` has a
strictly smaller divisor `x ∣ u` with `y < 2 * x`. -/
def DenseDivisors (u : Nat) : Prop :=
  ∀ y : Nat, y ∣ u → 3 < y → y < u → ∃ x : Nat, x ∣ u ∧ x < y ∧ y < 2 * x

/-- Every odd `u ≥ 9` divisible by `3` with `DenseDivisors u` has BOTH
`srsParts u = 3` AND `srsParts (2 * u) = 1`! -/
theorem srsParts_of_dense {u : Nat} (hodd : u % 2 = 1) (h3 : 3 ∣ u) (h9 : 9 ≤ u)
    (hdense : DenseDivisors u) :
    srsParts u = 3 ∧ srsParts (2 * u) = 1 := by
  have hu1 : 1 ≤ u := by omega
  have h1m : 1 ∈ divisors u := (mem_divisors_iff hu1).mpr ⟨by omega, Nat.one_dvd u⟩
  have h3m : 3 ∈ divisors u := (mem_divisors_iff hu1).mpr ⟨by omega, h3⟩
  have hum : u ∈ divisors u := (mem_divisors_iff hu1).mpr ⟨by omega, Nat.dvd_refl u⟩
  have hnd : (divisors u).Nodup := nodup_of_pairwise_lt (divisors_strictly_sorted u)
  constructor
  · -- Prove `srsParts u = 3`
    have heq0 : u = 2 ^ 0 * u := by simp
    conv => lhs; rw [heq0]
    rw [srs_miracle_formula 0 u hodd hu1, countShiftGaps_eq_filter _ _ (divisors_strictly_sorted u)]
    have hpow : 2 ^ (0 + 1) = 2 := rfl
    rw [hpow]
    let filt := (divisors u).filter (fun d =>
      decide ((∃ x ∈ divisors u, x < d) ∧ ∀ x ∈ divisors u, x < d → 2 * x ≤ d))
    have hnd_f : filt.Nodup := hnd.filter _
    have hnd_pair : ([3, u] : List Nat).Nodup := by simp [show 3 ≠ u by omega]
    have hiff : ∀ d, d ∈ filt ↔ d ∈ ([3, u] : List Nat) := by
      intro d
      simp only [filt, List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨hdm, ⟨x₀, hx₀, hx₀d⟩, hall⟩
        have hd_d := (mem_divisors_iff hu1).mp hdm
        have hd_le : d ≤ u := Nat.le_of_dvd (by omega) hd_d.2
        have hd_odd : d % 2 = 1 := by
          rcases hd_d.2 with ⟨t, ht⟩
          exact Classical.byContradiction fun hne => by
            have hde : d % 2 = 0 := by omega
            have : u % 2 = 0 := by rw [ht, Nat.mul_mod, hde]; simp
            omega
        have hx₀_d := (mem_divisors_iff hu1).mp hx₀
        by_cases hd3 : d = 3
        · exact Or.inl hd3
        · by_cases hdu : d = u
          · exact Or.inr hdu
          · exfalso
            have hd_gt3 : 3 < d := by omega
            have hd_ltu : d < u := by omega
            rcases hdense d hd_d.2 hd_gt3 hd_ltu with ⟨x, hxu, hxd, hd2x⟩
            have hx1 : 1 ≤ x := Nat.pos_of_dvd_of_pos hxu (by omega)
            have hxm : x ∈ divisors u := (mem_divisors_iff hu1).mpr ⟨hx1, hxu⟩
            have := hall x hxm hxd
            omega
      · rintro (rfl | rfl)
        · refine ⟨h3m, ⟨1, h1m, by omega⟩, fun x hx hx3 => ?_⟩
          have hx_d := (mem_divisors_iff hu1).mp hx
          have hx_odd : x % 2 = 1 := by
            rcases hx_d.2 with ⟨t, ht⟩
            exact Classical.byContradiction fun hne => by
              have hxe : x % 2 = 0 := by omega
              have : u % 2 = 0 := by rw [ht, Nat.mul_mod, hxe]; simp
              omega
          omega
        · refine ⟨hum, ⟨1, h1m, by omega⟩, fun x hx hxu => ?_⟩
          have hx_d := (mem_divisors_iff hu1).mp hx
          rcases hx_d.2 with ⟨t, ht⟩
          have ht_odd : t % 2 = 1 := by
            exact Classical.byContradiction fun hne => by
              have hte : t % 2 = 0 := by omega
              have : d % 2 = 0 := by rw [ht, Nat.mul_mod, hte]; simp
              omega
          have ht3 : 3 ≤ t := by
            have ht2 : 2 ≤ t := by
              cases t with
              | zero => simp at ht; omega
              | succ s => cases s with | zero => simp at ht; omega | succ _ => omega
            omega
          have : 2 * x ≤ t * x := Nat.mul_le_mul_right x (by omega)
          rw [Nat.mul_comm t x] at this
          omega
    have hlen : filt.length = ([3, u] : List Nat).length :=
      filter_length_eq_of_perm_mem hnd_f hnd_pair hiff
    change 1 + filt.length = 3
    rw [hlen]; rfl
  · -- Prove `srsParts (2 * u) = 1`
    have heq1 : 2 * u = 2 ^ 1 * u := by simp
    conv => lhs; rw [heq1]
    rw [srs_miracle_formula 1 u hodd hu1, countShiftGaps_eq_filter _ _ (divisors_strictly_sorted u)]
    have hpow : 2 ^ (1 + 1) = 4 := rfl
    rw [hpow]
    have hempty : (divisors u).filter (fun d =>
        decide ((∃ x ∈ divisors u, x < d) ∧ ∀ x ∈ divisors u, x < d → 4 * x ≤ d)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro d hdm
      simp only [decide_eq_true_eq]
      rintro ⟨⟨x₀, hx₀, hx₀d⟩, hall⟩
      have hd_d := (mem_divisors_iff hu1).mp hdm
      have hd_le : d ≤ u := Nat.le_of_dvd (by omega) hd_d.2
      have hd_odd : d % 2 = 1 := by
        rcases hd_d.2 with ⟨t, ht⟩
        exact Classical.byContradiction fun hne => by
          have hde : d % 2 = 0 := by omega
          have : u % 2 = 0 := by rw [ht, Nat.mul_mod, hde]; simp
          omega
      have hx₀_d := (mem_divisors_iff hu1).mp hx₀
      by_cases hd3 : d = 3
      · subst hd3
        have := hall 1 h1m (by omega); omega
      · by_cases hdu : d = u
        · subst hdu
          rcases h3 with ⟨w, hw⟩
          have hw1 : 1 ≤ w := by omega
          have hwu : w ∣ d := ⟨3, by rw [Nat.mul_comm]; exact hw⟩
          have hwm : w ∈ divisors d := (mem_divisors_iff hu1).mpr ⟨hw1, hwu⟩
          have := hall w hwm (by omega); omega
        · have hd_gt3 : 3 < d := by omega
          have hd_ltu : d < u := by omega
          rcases hdense d hd_d.2 hd_gt3 hd_ltu with ⟨x, hxu, hxd, hd2x⟩
          have hx1 : 1 ≤ x := Nat.pos_of_dvd_of_pos hxu (by omega)
          have hxm : x ∈ divisors u := (mem_divisors_iff hu1).mpr ⟨hx1, hxu⟩
          have := hall x hxm hxd; omega
    rw [hempty]; rfl

/-- Base case of density induction: `3^a * 5^b` has `DenseDivisors` for all `a ≥ 2, b ≥ 1`. -/
theorem dense_three_pow_five_pow {a b : Nat} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    DenseDivisors (3 ^ a * 5 ^ b) := by
  intro y hy hy3 hylt
  have hy1 : 1 ≤ y := by omega
  rcases extract_prime_power hy1 isPrime_3 with ⟨c, w, hyw, h3w, hw1⟩
  rcases extract_prime_power hw1 isPrime_5 with ⟨d, r, hwr, h5r, hr1⟩
  -- Show `r = 1` (since `r ∣ 3^a * 5^b` and `3 ∤ r, 5 ∤ r`):
  have hr_eq1 : r = 1 := by
    by_cases hr2 : 2 ≤ r
    · rcases exists_prime_dvd hr2 with ⟨p, hp, hpr⟩
      have hpy : p ∣ y := Nat.dvd_trans hpr ⟨3 ^ c * 5 ^ d, by rw [hyw, hwr]; grind⟩
      have hpm : p ∣ 3 ^ a * 5 ^ b := Nat.dvd_trans hpy hy
      rcases dvd_of_prime_dvd_mul hp hpm with h3p | h5p
      · have hp3 : p ∣ 3 := dvd_of_prime_dvd_pow hp h3p
        rcases isPrime_3.2 p hp3 with h1 | rfl
        · have := hp.1; omega
        · exact absurd (Nat.dvd_trans hpr (by rw [hwr]; exact Nat.dvd_mul_left r (5 ^ d))) h3w
      · have hp5 : p ∣ 5 := dvd_of_prime_dvd_pow hp h5p
        rcases isPrime_5.2 p hp5 with h1 | rfl
        · have := hp.1; omega
        · exact absurd hpr h5r
    · omega
  have hy_eq : y = 3 ^ c * 5 ^ d := by rw [hyw, hwr, hr_eq1, Nat.mul_one]
  -- Bound `c ≤ a` and `d ≤ b`:
  have hca : c ≤ a := by
    have h3c : 3 ^ c ∣ 3 ^ a * 5 ^ b := Nat.dvd_trans ⟨5 ^ d, hy_eq⟩ hy
    have hcop : Nat.Coprime (3 ^ c) (5 ^ b) := (by decide : Nat.Coprime 3 5).pow c b
    have h3ca : 3 ^ c ∣ 3 ^ a := hcop.dvd_of_dvd_mul_right h3c
    have hle : 3 ^ c ≤ 3 ^ a := Nat.le_of_dvd (Nat.pow_pos (by omega)) h3ca
    exact Classical.byContradiction fun hne => by
      have : 3 ^ a < 3 ^ c := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
  have hdb : d ≤ b := by
    have h5d : 5 ^ d ∣ 3 ^ a * 5 ^ b := Nat.dvd_trans ⟨3 ^ c, by rw [hy_eq, Nat.mul_comm]⟩ hy
    have hcop : Nat.Coprime (5 ^ d) (3 ^ a) := (by decide : Nat.Coprime 5 3).pow d a
    have h5db : 5 ^ d ∣ 5 ^ b := hcop.dvd_of_dvd_mul_left h5d
    have hle : 5 ^ d ≤ 5 ^ b := Nat.le_of_dvd (Nat.pow_pos (by omega)) h5db
    exact Classical.byContradiction fun hne => by
      have : 5 ^ b < 5 ^ d := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
  have hdvd_pair : ∀ c' d', c' ≤ a → d' ≤ b → 3 ^ c' * 5 ^ d' ∣ 3 ^ a * 5 ^ b := by
    intro c' d' hc' hd'
    exact Nat.mul_dvd_mul
      ⟨3 ^ (a - c'), by rw [← Nat.pow_add]; congr 1; omega⟩
      ⟨5 ^ (b - d'), by rw [← Nat.pow_add]; congr 1; omega⟩
  -- Split into the 3 elementary ratio cases (`9/5` and `5/3`):
  by_cases hd0 : d = 0
  · subst hd0
    simp only [Nat.pow_zero, Nat.mul_one] at hy_eq
    have hc2 : 2 ≤ c := by
      cases c with
      | zero => simp at hy_eq; omega
      | succ s => cases s with | zero => simp at hy_eq; omega | succ _ => omega
    refine ⟨3 ^ (c - 2) * 5, hdvd_pair (c - 2) 1 (by omega) hb, ?_, ?_⟩
    · have h3eq : 3 ^ c = 3 ^ (c - 2) * 9 := by
        have : 3 ^ c = 3 ^ (c - 2) * 3 ^ 2 := by rw [← Nat.pow_add]; congr 1; omega
        simpa using this
      rw [hy_eq, h3eq]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))
    · have h3eq : 3 ^ c = 3 ^ (c - 2) * 9 := by
        have : 3 ^ c = 3 ^ (c - 2) * 3 ^ 2 := by rw [← Nat.pow_add]; congr 1; omega
        simpa using this
      rw [hy_eq, h3eq]
      have : 2 * (3 ^ (c - 2) * 5) = 3 ^ (c - 2) * 10 := by grind
      rw [this]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))
  · by_cases hclt : c < a
    · refine ⟨3 ^ (c + 1) * 5 ^ (d - 1), hdvd_pair (c + 1) (d - 1) (by omega) (by omega), ?_, ?_⟩
      · have h5eq : 5 ^ d = 5 ^ (d - 1) * 5 := by
          have : d = (d - 1) + 1 := by omega
          conv => lhs; rw [this, Nat.pow_succ]
        have h3eq : 3 ^ (c + 1) = 3 ^ c * 3 := Nat.pow_succ 3 c
        have hpos : 0 < 3 ^ c * 5 ^ (d - 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
        have h1 : 3 ^ (c + 1) * 5 ^ (d - 1) = (3 ^ c * 5 ^ (d - 1)) * 3 := by rw [h3eq]; grind
        have h2 : y = (3 ^ c * 5 ^ (d - 1)) * 5 := by rw [hy_eq, h5eq]; grind
        rw [h1, h2]
        exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
      · have h5eq : 5 ^ d = 5 ^ (d - 1) * 5 := by
          have : d = (d - 1) + 1 := by omega
          conv => lhs; rw [this, Nat.pow_succ]
        have h3eq : 3 ^ (c + 1) = 3 ^ c * 3 := Nat.pow_succ 3 c
        have hpos : 0 < 3 ^ c * 5 ^ (d - 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
        have h1 : 2 * (3 ^ (c + 1) * 5 ^ (d - 1)) = (3 ^ c * 5 ^ (d - 1)) * 6 := by rw [h3eq]; grind
        have h2 : y = (3 ^ c * 5 ^ (d - 1)) * 5 := by rw [hy_eq, h5eq]; grind
        rw [h1, h2]
        exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
    · have hceq : c = a := by omega
      subst hceq
      have hdlt : d < b := by
        exact Classical.byContradiction fun hne => by
          have hdeq : d = b := by omega
          subst hdeq; rw [hy_eq] at hylt; omega
      refine ⟨3 ^ (c - 2) * 5 ^ (d + 1), hdvd_pair (c - 2) (d + 1) (by omega) (by omega), ?_, ?_⟩
      · have h3eq : 3 ^ c = 3 ^ (c - 2) * 9 := by
          have : 3 ^ c = 3 ^ (c - 2) * 3 ^ 2 := by rw [← Nat.pow_add]; congr 1; omega
          simpa using this
        have h5eq : 5 ^ (d + 1) = 5 ^ d * 5 := Nat.pow_succ 5 d
        have hpos : 0 < 3 ^ (c - 2) * 5 ^ d := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
        have h1 : 3 ^ (c - 2) * 5 ^ (d + 1) = (3 ^ (c - 2) * 5 ^ d) * 5 := by rw [h5eq]; grind
        have h2 : y = (3 ^ (c - 2) * 5 ^ d) * 9 := by rw [hy_eq, h3eq]; grind
        rw [h1, h2]
        exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
      · have h3eq : 3 ^ c = 3 ^ (c - 2) * 9 := by
          have : 3 ^ c = 3 ^ (c - 2) * 3 ^ 2 := by rw [← Nat.pow_add]; congr 1; omega
          simpa using this
        have h5eq : 5 ^ (d + 1) = 5 ^ d * 5 := Nat.pow_succ 5 d
        have hpos : 0 < 3 ^ (c - 2) * 5 ^ d := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
        have h1 : 2 * (3 ^ (c - 2) * 5 ^ (d + 1)) = (3 ^ (c - 2) * 5 ^ d) * 10 := by rw [h5eq]; grind
        have h2 : y = (3 ^ (c - 2) * 5 ^ d) * 9 := by rw [hy_eq, h3eq]; grind
        rw [h1, h2]
        exact Nat.mul_lt_mul_of_pos_left (by omega) hpos

/-- Inductive density step: multiplying a dense odd `u` by `q^a` preserves `DenseDivisors`
whenever `q ≥ 7` is a prime not dividing `u` with `9 * q < 2 * u`! -/
theorem dense_mul_prime_pow {u q a : Nat}
    (hu_odd : u % 2 = 1) (h3u : 3 ∣ u) (h9u : 9 ≤ u) (hdense : DenseDivisors u)
    (hq : IsPrime q) (hq7 : 7 ≤ q) (hqu : ¬ q ∣ u) (hbound : 9 * q < 2 * u) :
    DenseDivisors (u * q ^ a) := by
  -- Helper A: for any `N` with `3 < N ≤ u / 3`, there is `x ∣ u` with `x < N < 2 * x`.
  have hbrack : ∀ N, 3 < N → 3 * N ≤ u → ∃ x, x ∣ u ∧ x < N ∧ N < 2 * x := by
    intro N hN3 hNu
    rcases h3u with ⟨u3, hu3⟩
    have hu3_dvd : u3 ∣ u := ⟨3, by rw [Nat.mul_comm]; exact hu3⟩
    have hex : ∃ d, d ∣ u ∧ N ≤ d := ⟨u3, hu3_dvd, by omega⟩
    rcases exists_least (fun d => d ∣ u ∧ N ≤ d) hex with ⟨d, ⟨hdu, hNd⟩, hmin⟩
    have hd_le : d ≤ u3 := by
      exact Classical.byContradiction fun hne => hmin u3 (by omega) ⟨hu3_dvd, by omega⟩
    have hd_lt_u : d < u := by omega
    rcases hdense d hdu (by omega) hd_lt_u with ⟨x, hxu, hxd, hd2x⟩
    have hxN : x < N := Classical.byContradiction fun hne => hmin x hxd ⟨hxu, by omega⟩
    exact ⟨x, hxu, hxN, by omega⟩
  -- Helper B: there is `x ∣ u` with `q * x < u < 2 * (q * x)`.
  have hbrack_mul : ∃ x, x ∣ u ∧ q * x < u ∧ u < 2 * (q * x) := by
    rcases h3u with ⟨u3, hu3⟩
    have hu3_dvd : u3 ∣ u := ⟨3, by rw [Nat.mul_comm]; exact hu3⟩
    have hqu3 : u ≤ q * u3 := by
      have : 3 * u3 ≤ q * u3 := Nat.mul_le_mul_right u3 (by omega)
      omega
    rcases exists_least (fun d => d ∣ u ∧ u ≤ q * d) ⟨u3, hu3_dvd, hqu3⟩ with ⟨d, ⟨hdu, hqud⟩, hmin⟩
    have hd_le : d ≤ u3 := Classical.byContradiction fun hne => hmin u3 (by omega) ⟨hu3_dvd, hqu3⟩
    have hd3 : 3 < d := by
      exact Classical.byContradiction fun hne => by
        have : q * d ≤ q * 3 := Nat.mul_le_mul_left q (by omega)
        omega
    rcases hdense d hdu hd3 (by omega) with ⟨x, hxu, hxd, hd2x⟩
    have hqx_lt : q * x < u := Classical.byContradiction fun hne => hmin x hxd ⟨hxu, by omega⟩
    have hlt2 : q * d < q * (2 * x) := Nat.mul_lt_mul_of_pos_left hd2x (by omega)
    exact ⟨x, hxu, hqx_lt, by grind⟩
  -- Main proof for arbitrary `y ∣ u * q^a` with `3 < y < u * q^a`:
  intro y hy hy3 hylt
  have hy1 : 1 ≤ y := by omega
  rcases extract_prime_power hy1 hq with ⟨c, d, hycd, hqd, hd1⟩
  -- Show `d ∣ u` and `c ≤ a`:
  have hcop_dq : Nat.Coprime d (q ^ a) := by
    have hcop1 : Nat.Coprime d q := by
      unfold Nat.Coprime
      rcases hq.2 _ (Nat.gcd_dvd_right d q) with h1 | hq'
      · exact h1
      · exact absurd (hq' ▸ Nat.gcd_dvd_left d q) hqd
    exact hcop1.pow_right a
  have hdu : d ∣ u := hcop_dq.dvd_of_dvd_mul_right (Nat.dvd_trans ⟨q ^ c, by rw [hycd, Nat.mul_comm]⟩ hy)
  have hca : c ≤ a := by
    have hqc : q ^ c ∣ u * q ^ a := Nat.dvd_trans ⟨d, hycd⟩ hy
    have hcop_qu : Nat.Coprime (q ^ c) u := by
      have hcop1 : Nat.Coprime q u := by
        unfold Nat.Coprime
        rcases hq.2 _ (Nat.gcd_dvd_left q u) with h1 | hq'
        · exact h1
        · exact absurd (hq' ▸ Nat.gcd_dvd_right q u) hqu
      exact hcop1.pow_left c
    have hqca : q ^ c ∣ q ^ a := hcop_qu.dvd_of_dvd_mul_left hqc
    have hle : q ^ c ≤ q ^ a := Nat.le_of_dvd (Nat.pow_pos (by omega)) hqca
    exact Classical.byContradiction fun hne => by
      have : q ^ a < q ^ c := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
  have hd_odd : d % 2 = 1 := by
    rcases hdu with ⟨t, ht⟩
    exact Classical.byContradiction fun hne => by
      have hde : d % 2 = 0 := by omega
      have : u % 2 = 0 := by rw [ht, Nat.mul_mod, hde]; simp
      omega
  have hd_le : d ≤ u := Nat.le_of_dvd (by omega) hdu
  have hdvd_prod : ∀ d' c', d' ∣ u → c' ≤ a → d' * q ^ c' ∣ u * q ^ a := by
    intro d' c' hd' hc'
    exact Nat.mul_dvd_mul hd' ⟨q ^ (a - c'), by rw [← Nat.pow_add]; congr 1; omega⟩
  by_cases hd_mid : 3 < d ∧ d < u
  · -- Case 1: `3 < d < u`
    rcases hdense d hdu hd_mid.1 hd_mid.2 with ⟨x, hxu, hxd, hd2x⟩
    have hqc_pos : 0 < q ^ c := Nat.pow_pos (by omega)
    refine ⟨x * q ^ c, hdvd_prod x c hxu hca, ?_, ?_⟩
    · rw [hycd, Nat.mul_comm (q ^ c) d]
      exact Nat.mul_lt_mul_of_pos_right hxd hqc_pos
    · rw [hycd, Nat.mul_comm (q ^ c) d, show 2 * (x * q ^ c) = (2 * x) * q ^ c by grind]
      exact Nat.mul_lt_mul_of_pos_right hd2x hqc_pos
  · by_cases hd_eq1 : d = 1
    · -- Case 2: `d = 1`, so `c ≥ 1` and `y = q^c`
      subst hd_eq1
      rw [Nat.mul_one] at hycd
      have hc1 : 1 ≤ c := by cases c with | zero => simp at hycd; omega | succ _ => omega
      rcases hbrack q (by omega) (by omega) with ⟨x, hxu, hxq, hq2x⟩
      have hqc_pos : 0 < q ^ (c - 1) := Nat.pow_pos (by omega)
      have hqeq : q ^ c = q * q ^ (c - 1) := by
        have : c = (c - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ']
      refine ⟨x * q ^ (c - 1), hdvd_prod x (c - 1) hxu (by omega), ?_, ?_⟩
      · rw [hycd, hqeq]
        exact Nat.mul_lt_mul_of_pos_right hxq hqc_pos
      · rw [hycd, hqeq, show 2 * (x * q ^ (c - 1)) = (2 * x) * q ^ (c - 1) by grind]
        exact Nat.mul_lt_mul_of_pos_right hq2x hqc_pos
    · by_cases hd_eq3 : d = 3
      · -- Case 3: `d = 3`, so `c ≥ 1` and `y = 3 * q^c`
        subst hd_eq3
        have hc1 : 1 ≤ c := by cases c with | zero => simp at hycd; omega | succ _ => omega
        have hqc_pos : 0 < q ^ (c - 1) := Nat.pow_pos (by omega)
        have hqeq : q ^ c * 3 = (3 * q) * q ^ (c - 1) := by
          have : q ^ c = q * q ^ (c - 1) := by
            have hc' : c = (c - 1) + 1 := by omega
            conv => lhs; rw [hc', Nat.pow_succ']
          rw [this]; grind
        by_cases h3q : 3 * (3 * q) ≤ u
        · rcases hbrack (3 * q) (by omega) h3q with ⟨x, hxu, hx3q, h3q2x⟩
          refine ⟨x * q ^ (c - 1), hdvd_prod x (c - 1) hxu (by omega), ?_, ?_⟩
          · rw [hycd, hqeq]
            exact Nat.mul_lt_mul_of_pos_right hx3q hqc_pos
          · rw [hycd, hqeq, show 2 * (x * q ^ (c - 1)) = (2 * x) * q ^ (c - 1) by grind]
            exact Nat.mul_lt_mul_of_pos_right h3q2x hqc_pos
        · rcases h3u with ⟨u3, hu3⟩
          have hu3_dvd : u3 ∣ u := ⟨3, by rw [Nat.mul_comm]; exact hu3⟩
          refine ⟨u3 * q ^ (c - 1), hdvd_prod u3 (c - 1) hu3_dvd (by omega), ?_, ?_⟩
          · rw [hycd, hqeq]
            exact Nat.mul_lt_mul_of_pos_right (by omega) hqc_pos
          · rw [hycd, hqeq, show 2 * (u3 * q ^ (c - 1)) = (2 * u3) * q ^ (c - 1) by grind]
            exact Nat.mul_lt_mul_of_pos_right (by omega) hqc_pos
      · -- Case 4: `d = u`, so `c < a` and `y = u * q^c`
        have hd_equ : d = u := by omega
        subst hd_equ
        have hclt : c < a := by
          exact Classical.byContradiction fun hne => by
            have hceq : c = a := by omega
            subst hceq; rw [hycd, Nat.mul_comm] at hylt; omega
        rcases hbrack_mul with ⟨x, hxu, hqxu, hu2qx⟩
        have hqc_pos : 0 < q ^ c := Nat.pow_pos (by omega)
        have hqeq : x * q ^ (c + 1) = (q * x) * q ^ c := by rw [Nat.pow_succ']; grind
        refine ⟨x * q ^ (c + 1), hdvd_prod x (c + 1) hxu (by omega), ?_, ?_⟩
        · rw [hycd, Nat.mul_comm (q ^ c) d, hqeq]
          exact Nat.mul_lt_mul_of_pos_right hqxu hqc_pos
        · rw [hycd, Nat.mul_comm (q ^ c) d, hqeq, show 2 * ((q * x) * q ^ c) = (2 * (q * x)) * q ^ c by grind]
          exact Nat.mul_lt_mul_of_pos_right hu2qx hqc_pos

/-- Predicate: `m` is an odd positive integer divisible by `9` and `5` whose prime divisors
form an initial segment of odd primes `{3, 5, ..., q_t}`. -/
def IsInitialOddPrimeProduct (m : Nat) : Prop :=
  1 ≤ m ∧ m % 2 = 1 ∧ 9 ∣ m ∧ 5 ∣ m ∧
  ∀ p q : Nat, IsPrime p → IsPrime q → p % 2 = 1 → p < q → q ∣ m → p ∣ m

/-- **Key Density Theorem** (proved with Euclid's `N = 2*Q - 3`, ZERO Bertrand's postulate!):
Every `m` satisfying `IsInitialOddPrimeProduct m` has `DenseDivisors m`! -/
theorem dense_of_initialOddPrimeProduct (m : Nat) (hm : IsInitialOddPrimeProduct m) :
    DenseDivisors m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases hm with ⟨hm1, hmodd, h9m, h5m, hinit⟩
    have hm45 : 45 ≤ m := by
      have hcop : Nat.Coprime 9 5 := by decide
      exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h9m h5m)
    rcases exists_max_prime_dvd (by omega : 2 ≤ m) with ⟨q, hq, hqm, hqmax⟩
    have hq_odd : q % 2 = 1 := by
      rcases hqm with ⟨t, ht⟩
      exact Classical.byContradiction fun hne => by
        have hqe : q % 2 = 0 := by omega
        have : m % 2 = 0 := by rw [ht, Nat.mul_mod, hqe]; simp
        omega
    by_cases hq5 : q ≤ 5
    · -- All prime factors of `m` are in `{3, 5}`, so `m = 3^a * 5^b` with `a ≥ 2, b ≥ 1`!
      rcases extract_prime_power hm1 isPrime_3 with ⟨a, w, hmw, h3w, hw1⟩
      rcases extract_prime_power hw1 isPrime_5 with ⟨b, r, hwr, h5r, hr1⟩
      have hr1_eq : r = 1 := by
        by_cases hr2 : 2 ≤ r
        · rcases exists_prime_dvd hr2 with ⟨p, hp, hpr⟩
          have hpm : p ∣ m := Nat.dvd_trans hpr ⟨3 ^ a * 5 ^ b, by rw [hmw, hwr]; grind⟩
          have hp_le : p ≤ 5 := Nat.le_trans (hqmax p hp hpm) hq5
          have hp_odd : p % 2 = 1 := by
            rcases hpm with ⟨t, ht⟩
            exact Classical.byContradiction fun hne => by
              have hpe : p % 2 = 0 := by omega
              have : m % 2 = 0 := by rw [ht, Nat.mul_mod, hpe]; simp
              omega
          have hp35 : p = 3 ∨ p = 5 := by have := hp.1; omega
          rcases hp35 with rfl | rfl
          · exact absurd (Nat.dvd_trans hpr (by rw [hwr]; exact Nat.dvd_mul_left r (5 ^ b))) h3w
          · exact absurd hpr h5r
        · omega
      have hmeq : m = 3 ^ a * 5 ^ b := by rw [hmw, hwr, hr1_eq, Nat.mul_one]
      have ha2 : 2 ≤ a := by
        cases a with
        | zero =>
          simp only [Nat.pow_zero, Nat.one_mul] at hmeq
          have hcop : Nat.Coprime 9 (5 ^ b) := (by decide : Nat.Coprime 9 5).pow_right b
          have : 9 ∣ 1 := by rw [hmeq] at h9m; exact hcop.dvd_of_dvd_mul_right (by simpa using h9m)
          have := Nat.le_of_dvd (by omega) this; omega
        | succ s =>
          cases s with
          | zero =>
            simp only [Nat.zero_add, Nat.pow_one] at hmeq
            rw [hmeq] at h9m
            have h3b : 3 ∣ 5 ^ b := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 3) (by simpa [show 9 = 3 * 3 from rfl] using h9m)
            have h35 : 3 ∣ 5 := dvd_of_prime_dvd_pow isPrime_3 h3b
            rcases h35 with ⟨t, ht⟩; omega
          | succ _ => omega
      have hb1 : 1 ≤ b := by
        cases b with
        | zero =>
          simp only [Nat.pow_zero, Nat.mul_one] at hmeq
          rw [hmeq] at h5m
          have h53 : 5 ∣ 3 := dvd_of_prime_dvd_pow isPrime_5 h5m
          rcases h53 with ⟨t, ht⟩; omega
        | succ _ => omega
      rw [hmeq]
      exact dense_three_pow_five_pow ha2 hb1
    · -- `q ≥ 7`: factor `m = u * q^a`, apply IH to `u`, and prove `9 * q < 2 * u` via Euclid!
      have hq7 : 7 ≤ q := by omega
      rcases extract_prime_power hm1 hq with ⟨a, u, hmu, hqu, hu1⟩
      have ha1 : 1 ≤ a := by
        cases a with | zero => simp at hmu; subst hmu; exact absurd hqm hqu | succ _ => omega
      have hu_lt_m : u < m := by
        have hqa2 : 2 ≤ q ^ a := by
          have : q ^ 1 ≤ q ^ a := Nat.pow_le_pow_right (by omega) ha1
          simp at this; omega
        have : 1 * u < q ^ a * u := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      have hu_odd : u % 2 = 1 := by
        exact Classical.byContradiction fun hne => by
          have hue : u % 2 = 0 := by omega
          have : m % 2 = 0 := by rw [hmu, Nat.mul_mod, hue]; simp
          omega
      have hcop_q9 : Nat.Coprime (q ^ a) 9 := by
        have hcop3 : Nat.Coprime q 3 := by
          unfold Nat.Coprime
          rcases isPrime_3.2 _ (Nat.gcd_dvd_right q 3) with h1 | h3'
          · exact h1
          · exfalso
            have h3q : 3 ∣ q := h3' ▸ Nat.gcd_dvd_left q 3
            rcases hq.2 3 h3q with h1 | h2 <;> omega
        have hcop9 : Nat.Coprime q 9 := by simpa [show 9 = 3 ^ 2 from rfl] using hcop3.pow_right 2
        exact hcop9.pow_left a
      have h9u : 9 ∣ u := hcop_q9.symm.dvd_of_dvd_mul_left (hmu ▸ h9m)
      have hcop_q5 : Nat.Coprime (q ^ a) 5 := by
        have hcop5 : Nat.Coprime q 5 := by
          unfold Nat.Coprime
          rcases isPrime_5.2 _ (Nat.gcd_dvd_right q 5) with h1 | h5'
          · exact h1
          · exfalso
            have h5q : 5 ∣ q := h5' ▸ Nat.gcd_dvd_left q 5
            rcases hq.2 5 h5q with h1 | h2 <;> omega
        exact hcop5.pow_left a
      have h5u : 5 ∣ u := hcop_q5.symm.dvd_of_dvd_mul_left (hmu ▸ h5m)
      have hu_init : IsInitialOddPrimeProduct u := by
        refine ⟨hu1, hu_odd, h9u, h5u, fun p r hp hr hp_odd hpr hru => ?_⟩
        have hrm : r ∣ m := Nat.dvd_trans hru ⟨q ^ a, by rw [hmu, Nat.mul_comm]⟩
        have hpm : p ∣ m := hinit p r hp hr hp_odd hpr hrm
        have hr_lt_q : r < q := by
          have hr_le : r ≤ q := hqmax r hr hrm
          by_cases hrq : r = q
          · subst hrq; exact absurd hru hqu
          · omega
        have hcop_pq : Nat.Coprime p (q ^ a) := by
          have hcop1 : Nat.Coprime p q := by
            unfold Nat.Coprime
            rcases hp.2 _ (Nat.gcd_dvd_left p q) with h1 | hp'
            · exact h1
            · exfalso
              have hpq : p ∣ q := hp' ▸ Nat.gcd_dvd_right p q
              rcases hq.2 p hpq with h1 | h2
              · have := hp.1; omega
              · omega
          exact hcop1.pow_right a
        exact hcop_pq.dvd_of_dvd_mul_left (hmu ▸ hpm)
      have hdense_u : DenseDivisors u := ih u hu_lt_m hu_init
      have hu45 : 45 ≤ u := by
        have hcop : Nat.Coprime 9 5 := by decide
        exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h9u h5u)
      have hbound : 9 * q < 2 * u := by
        by_cases hq7_eq : q = 7
        · subst hq7_eq; omega
        · have hq11 : 11 ≤ q := by
            by_cases hq9 : q = 9
            · subst hq9; exfalso; rcases hq.2 3 ⟨3, rfl⟩ with h1 | h2 <;> omega
            · omega
          -- Euclid's trick: `Q = ∏_{5 ≤ p < q} p`, `N = 2 * Q - 3` has prime factor `p ≥ q`!
          rcases exists_prod_primes_lt q with ⟨Q, hQ1, hQ_pr, hQ_dvd⟩
          have hall_u : ∀ p, IsPrime p → 5 ≤ p → p < q → p ∣ u := by
            intro p hp hp5 hpq
            have hp_odd : p % 2 = 1 := by
              exact Classical.byContradiction fun hne => by
                have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
                rcases hp.2 2 h2p with h1 | h2 <;> omega
            have hpm : p ∣ m := hinit p q hp hq hp_odd hpq hqm
            have hcop_pq : Nat.Coprime p (q ^ a) := by
              have hcop1 : Nat.Coprime p q := by
                unfold Nat.Coprime
                rcases hp.2 _ (Nat.gcd_dvd_left p q) with h1 | hp'
                · exact h1
                · exfalso
                  have hpq' : p ∣ q := hp' ▸ Nat.gcd_dvd_right p q
                  rcases hq.2 p hpq' with h1 | h2
                  · have := hp.1; omega
                  · omega
              exact hcop1.pow_right a
            exact hcop_pq.dvd_of_dvd_mul_left (hmu ▸ hpm)
          have hQu : Q ∣ u := hQ_dvd u hu1 hall_u
          have h3Q : ¬ 3 ∣ Q := fun h => by have := (hQ_pr 3 isPrime_3).mp h; omega
          have hcop9Q : Nat.Coprime 9 Q := by
            have hcop3Q : Nat.Coprime 3 Q := by
              unfold Nat.Coprime
              rcases isPrime_3.2 _ (Nat.gcd_dvd_left 3 Q) with h1 | h3'
              · exact h1
              · exact absurd (h3' ▸ Nat.gcd_dvd_right 3 Q) h3Q
            simpa [show 9 = 3 ^ 2 from rfl] using hcop3Q.pow_left 2
          have h9Qu : 9 * Q ≤ u := Nat.le_of_dvd (by omega) (hcop9Q.mul_dvd_of_dvd_of_dvd h9u hQu)
          have h5Q : 5 ∣ Q := (hQ_pr 5 isPrime_5).mpr ⟨by omega, by omega⟩
          have h7Q : 7 ∣ Q := (hQ_pr 7 isPrime_7).mpr ⟨by omega, by omega⟩
          have h35Q : 35 ≤ Q := Nat.le_of_dvd (by omega) ((by decide : Nat.Coprime 5 7).mul_dvd_of_dvd_of_dvd h5Q h7Q)
          let N := 2 * Q - 3
          have hN2 : 2 ≤ N := by omega
          rcases exists_prime_dvd hN2 with ⟨p, hp, hpN⟩
          have hp_le_N : p ≤ N := Nat.le_of_dvd (by omega) hpN
          have hp_odd : p % 2 = 1 := by
            have hN_odd : N % 2 = 1 := by omega
            rcases hpN with ⟨t, ht⟩
            exact Classical.byContradiction fun hne => by
              have hpe : p % 2 = 0 := by omega
              have : N % 2 = 0 := by rw [ht, Nat.mul_mod, hpe]; simp
              omega
          have hp_ne3 : p ≠ 3 := by
            intro h3eq; subst h3eq
            have h3_2Q : 3 ∣ 2 * Q := by
              have : 2 * Q = N + 3 := by omega
              rw [this]
              exact Nat.dvd_add hpN (Nat.dvd_refl 3)
            have h3Q' : 3 ∣ Q := (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3_2Q
            exact h3Q h3Q'
          have hp5 : 5 ≤ p := by have := hp.1; omega
          have hq_le_p : q ≤ p := by
            exact Classical.byContradiction fun hne => by
              have hpQ : p ∣ Q := (hQ_pr p hp).mpr ⟨hp5, by omega⟩
              have hp2Q : p ∣ 2 * Q := Nat.dvd_trans hpQ (Nat.dvd_mul_left Q 2)
              have hp3 : p ∣ 3 := by
                have hadd : N + 3 = 2 * Q := by omega
                rcases hpN with ⟨t₁, ht₁⟩
                rcases hp2Q with ⟨t₂, ht₂⟩
                refine ⟨t₂ - t₁, ?_⟩
                rw [Nat.mul_sub_left_distrib, ← ht₁, ← ht₂]; omega
              have := Nat.le_of_dvd (by omega) hp3
              omega
          omega
      rw [hmu, Nat.mul_comm (q ^ a) u]
      have h3u : 3 ∣ u := Nat.dvd_trans ⟨3, rfl⟩ h9u
      exact dense_mul_prime_pow hu_odd h3u (by omega) hdense_u hq hq7 hqu hbound

/-- `m = A038547(i)`: smallest odd positive integer having exactly `i` divisors. -/
def IsMinOddWithDivCount (i m : Nat) : Prop :=
  1 ≤ m ∧ m % 2 = 1 ∧ (divisors m).length = i ∧
  ∀ n : Nat, 1 ≤ n → n % 2 = 1 → (divisors n).length = i → m ≤ n

/-- `k = T(i, j)` (OEIS A384704): smallest positive integer with `i` odd divisors and `srsParts k = j`. -/
def IsMinT (i j k : Nat) : Prop :=
  1 ≤ k ∧ oddDivCount k = i ∧ srsParts k = j ∧
  ∀ n : Nat, 1 ≤ n → oddDivCount n = i → srsParts n = j → k ≤ n

theorem minOdd_unique {i m₁ m₂ : Nat}
    (h1 : IsMinOddWithDivCount i m₁) (h2 : IsMinOddWithDivCount i m₂) : m₁ = m₂ :=
  Nat.le_antisymm (h1.2.2.2 m₂ h2.1 h2.2.1 h2.2.2.1) (h2.2.2.2 m₁ h1.1 h1.2.1 h1.2.2.1)

theorem minT_unique {i j k₁ k₂ : Nat}
    (h1 : IsMinT i j k₁) (h2 : IsMinT i j k₂) : k₁ = k₂ :=
  Nat.le_antisymm (h1.2.2.2 k₂ h2.1 h2.2.1 h2.2.2.1) (h2.2.2.2 k₁ h1.1 h1.2.1 h1.2.2.1)

/-- `A038547(i)` exists for every `i ≥ 1`. -/
theorem exists_minOddWithDivCount (i : Nat) (hi : 1 ≤ i) :
    ∃ m : Nat, IsMinOddWithDivCount i m := by
  have hodd3 : 3 ^ (i - 1) % 2 = 1 := by
    have haux : ∀ n, 3 ^ n % 2 = 1 := fun n => by
      induction n with | zero => rfl | succ t ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
    exact haux (i - 1)
  have hex : ∃ n, 1 ≤ n ∧ n % 2 = 1 ∧ (divisors n).length = i :=
    ⟨3 ^ (i - 1), Nat.one_le_pow _ _ (by omega), hodd3,
     by rw [divisors_prime_pow_length 3 (i - 1) isPrime_3]; omega⟩
  rcases exists_least (fun n => 1 ≤ n ∧ n % 2 = 1 ∧ (divisors n).length = i) hex with
    ⟨m, ⟨hm1, hmodd, hlen⟩, hmin⟩
  refine ⟨m, hm1, hmodd, hlen, fun n hn1 hnodd hnlen => ?_⟩
  exact Classical.byContradiction fun hne => hmin n (by omega) ⟨hn1, hnodd, hnlen⟩

/-- Swap lemma: in `m = A038547(i)`, smaller odd primes carry ≥ exponents than larger odd primes! -/
theorem minOdd_exp_ge {i m p q a b u w : Nat}
    (hm : IsMinOddWithDivCount i m)
    (hp : IsPrime p) (hq : IsPrime q) (hp_odd : p % 2 = 1) (hpq : p < q)
    (hmu : m = p ^ a * u) (hpu : ¬ p ∣ u) (_hu1 : 1 ≤ u)
    (huw : u = q ^ b * w) (hqw : ¬ q ∣ w) (hw1 : 1 ≤ w) :
    b ≤ a := by
  rcases hm with ⟨hm1, hmodd, hmlen, hmin⟩
  have hq_odd : q % 2 = 1 := by
    have := hp.1
    exact Classical.byContradiction fun hne => by
      have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hq.2 2 h2q with h1 | h2 <;> omega
  have hp_not_w : ¬ p ∣ w := fun h => hpu (by rw [huw]; exact Nat.dvd_trans h (Nat.dvd_mul_left w (q ^ b)))
  have hcop_pq : Nat.Coprime p q := by
    unfold Nat.Coprime
    rcases hp.2 _ (Nat.gcd_dvd_left p q) with h1 | hp'
    · exact h1
    · exfalso
      have hpq' : p ∣ q := hp' ▸ Nat.gcd_dvd_right p q
      rcases hq.2 p hpq' with h1 | h2
      · have := hp.1; omega
      · omega
  have hcop_pw : Nat.Coprime p w := by
    unfold Nat.Coprime
    rcases hp.2 _ (Nat.gcd_dvd_left p w) with h1 | hp'
    · exact h1
    · exact absurd (hp' ▸ Nat.gcd_dvd_right p w) hp_not_w
  have hcop_qw : Nat.Coprime q w := by
    unfold Nat.Coprime
    rcases hq.2 _ (Nat.gcd_dvd_left q w) with h1 | hq'
    · exact h1
    · exact absurd (hq' ▸ Nat.gcd_dvd_right q w) hqw
  have hpow_odd : ∀ x k, x % 2 = 1 → x ^ k % 2 = 1 := fun x k hx => by
    induction k with | zero => rfl | succ t ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hx]
  have hw_odd : w % 2 = 1 := by
    exact Classical.byContradiction fun hne => by
      have hwe : w % 2 = 0 := by omega
      have h2w : 2 ∣ w := Nat.dvd_of_mod_eq_zero hwe
      have h2m : 2 ∣ m := Nat.dvd_trans h2w ⟨p ^ a * q ^ b, by rw [hmu, huw]; grind⟩
      have : m % 2 = 0 := Nat.mod_eq_zero_of_dvd h2m
      omega
  exact Classical.byContradiction fun hne => by
    have hab : a < b := by omega
    let m' := p ^ b * (q ^ a * w)
    have hm'1 : 1 ≤ m' :=
      Nat.mul_pos (Nat.one_le_pow _ _ (by have := hp.1; omega))
        (Nat.mul_pos (Nat.one_le_pow _ _ (by have := hq.1; omega)) hw1)
    have hm'_odd : m' % 2 = 1 := by
      show (p ^ b * (q ^ a * w)) % 2 = 1
      rw [Nat.mul_mod, Nat.mul_mod (q ^ a) w, hpow_odd p b hp_odd, hpow_odd q a hq_odd, hw_odd]
    have hcop_m1 : Nat.Coprime (p ^ a) (q ^ b * w) :=
      (hcop_pq.pow a b).mul_right (hcop_pw.pow_left a)
    have hcop_m2 : Nat.Coprime (p ^ b) (q ^ a * w) :=
      (hcop_pq.pow b a).mul_right (hcop_pw.pow_left b)
    have hlen_m : (divisors m).length = (a + 1) * ((b + 1) * (divisors w).length) := by
      rw [hmu, huw,
          divisors_coprime_length (Nat.one_le_pow _ _ (by have := hp.1; omega))
            (Nat.mul_pos (Nat.one_le_pow _ _ (by have := hq.1; omega)) hw1) hcop_m1,
          divisors_coprime_length (Nat.one_le_pow _ _ (by have := hq.1; omega)) hw1 (hcop_qw.pow_left b),
          divisors_prime_pow_length p a hp, divisors_prime_pow_length q b hq]
    have hlen_m' : (divisors m').length = (b + 1) * ((a + 1) * (divisors w).length) := by
      simp only [m']
      rw [divisors_coprime_length (Nat.one_le_pow _ _ (by have := hp.1; omega))
            (Nat.mul_pos (Nat.one_le_pow _ _ (by have := hq.1; omega)) hw1) hcop_m2,
          divisors_coprime_length (Nat.one_le_pow _ _ (by have := hq.1; omega)) hw1 (hcop_qw.pow_left a),
          divisors_prime_pow_length p b hp, divisors_prime_pow_length q a hq]
    have hlen_eq : (divisors m').length = i := by
      rw [hlen_m', ← hmlen, hlen_m]; grind
    have hm'_lt : m' < m := by
      have hba : 1 ≤ b - a := by omega
      have hpow_lt : p ^ (b - a) < q ^ (b - a) := by
        have haux : ∀ k, 1 ≤ k → p ^ k < q ^ k := by
          intro k hk
          induction k with
          | zero => omega
          | succ t ih =>
            cases t with
            | zero => simpa using hpq
            | succ s =>
              have hprev := ih (by omega)
              rw [Nat.pow_succ, Nat.pow_succ]
              calc p ^ (s + 1) * p
                _ < q ^ (s + 1) * p := Nat.mul_lt_mul_of_pos_right hprev (by have := hp.1; omega)
                _ < q ^ (s + 1) * q := Nat.mul_lt_mul_of_pos_left hpq (Nat.pow_pos (by have := hq.1; omega))
        exact haux (b - a) hba
      have hcommon_pos : 0 < p ^ a * q ^ a * w :=
        Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega))
          (Nat.pow_pos (by have := hq.1; omega))) hw1
      have hm'_eq : m' = (p ^ a * q ^ a * w) * p ^ (b - a) := by
        have hp_b : p ^ b = p ^ a * p ^ (b - a) := by rw [← Nat.pow_add]; congr 1; omega
        simp only [m', hp_b]; grind
      have hm_eq : m = (p ^ a * q ^ a * w) * q ^ (b - a) := by
        have hq_b : q ^ b = q ^ a * q ^ (b - a) := by rw [← Nat.pow_add]; congr 1; omega
        rw [hmu, huw, hq_b]; grind
      rw [hm'_eq, hm_eq]
      exact Nat.mul_lt_mul_of_pos_left hpow_lt hcommon_pos
    have hle : m ≤ m' := hmin m' hm'1 hm'_odd hlen_eq
    omega

/-- In `m = A038547(i)`, the prime divisors of `m` form an initial segment of odd primes! -/
theorem minOdd_initial_primes {i m : Nat} (hm : IsMinOddWithDivCount i m) :
    ∀ p q : Nat, IsPrime p → IsPrime q → p % 2 = 1 → p < q → q ∣ m → p ∣ m := by
  intro p q hp hq hp_odd hpq hqm
  rcases extract_prime_power hm.1 hp with ⟨a, u, hmu, hpu, hu1⟩
  rcases extract_prime_power hu1 hq with ⟨b, w, huw, hqw, hw1⟩
  have hba : b ≤ a := minOdd_exp_ge hm hp hq hp_odd hpq hmu hpu hu1 huw hqw hw1
  have hb1 : 1 ≤ b := by
    cases b with
    | zero =>
      simp only [Nat.pow_zero, Nat.one_mul] at huw
      subst huw
      have hcop : Nat.Coprime q (p ^ a) := by
        have hcop1 : Nat.Coprime q p := by
          unfold Nat.Coprime
          rcases hp.2 _ (Nat.gcd_dvd_right q p) with h1 | hp'
          · exact h1
          · exfalso
            have hpq' : p ∣ q := hp' ▸ Nat.gcd_dvd_left q p
            rcases hq.2 p hpq' with h1 | h2
            · have := hp.1; omega
            · omega
        exact hcop1.pow_right a
      exact absurd (hcop.dvd_of_dvd_mul_left (hmu ▸ hqm)) hqw
    | succ _ => omega
  have ha1 : 1 ≤ a := by omega
  have hp_dvd_pa : p ∣ p ^ a := ⟨p ^ (a - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩
  rw [hmu]
  exact Nat.dvd_trans hp_dvd_pa (Nat.dvd_mul_right (p ^ a) u)

/-- For EVERY composite `i ≥ 4` with `i ≠ 4` and `i ≠ 8`, `m = A038547(i)` satisfies
`IsInitialOddPrimeProduct m`! -/
theorem minOdd_initialOddPrimeProduct {i m : Nat} (hi4 : 4 ≤ i) (hcomp : ¬ IsPrime i)
    (hne4 : i ≠ 4) (hne8 : i ≠ 8) (hm : IsMinOddWithDivCount i m) :
    IsInitialOddPrimeProduct m := by
  have hinit := minOdd_initial_primes hm
  have hpow_odd : ∀ x k, x % 2 = 1 → x ^ k % 2 = 1 := fun x k hx => by
    induction k with | zero => rfl | succ t ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hx]
  -- Step 1: prove `5 ∣ m` (otherwise `m = 3^(i-1)` beaten by `3^(v-1) * 5^(u-1)`!)
  have h5m : 5 ∣ m := by
    exact Classical.byContradiction fun hnot5 => by
      rcases extract_prime_power hm.1 isPrime_3 with ⟨a, u, hmu, h3u, hu1⟩
      have hu_eq1 : u = 1 := by
        by_cases hu2 : 2 ≤ u
        · rcases exists_prime_dvd hu2 with ⟨q, hq, hqu⟩
          have hqm : q ∣ m := Nat.dvd_trans hqu ⟨3 ^ a, by rw [hmu, Nat.mul_comm]⟩
          have hq_odd : q % 2 = 1 := by
            rcases hqm with ⟨t, ht⟩
            exact Classical.byContradiction fun hne => by
              have hqe : q % 2 = 0 := by omega
              have : m % 2 = 0 := by rw [ht, Nat.mul_mod, hqe]; simp
              have := hm.2.1; omega
          have hq_ne3 : q ≠ 3 := fun h => h3u (h ▸ hqu)
          have hq5 : 5 ≤ q := by have := hq.1; omega
          by_cases hq5_eq : q = 5
          · subst hq5_eq; exact False.elim (hnot5 hqm)
          · exact False.elim (hnot5 (hinit 5 q isPrime_5 hq (by decide) (by omega) hqm))
        · omega
      have hmeq : m = 3 ^ a := by rw [hmu, hu_eq1, Nat.mul_one]
      have hai : a + 1 = i := by
        have := hm.2.2.1; rw [hmeq, divisors_prime_pow_length 3 a isPrime_3] at this; exact this
      -- Since `i ≥ 4` is composite, write `i = u * v` with `2 ≤ u, 2 ≤ v`!
      have hex_uv : ∃ u v, 2 ≤ u ∧ 2 ≤ v ∧ u * v = i := by
        have hnot : ¬ ∀ d, d ∣ i → d = 1 ∨ d = i := fun hall => hcomp ⟨by omega, hall⟩
        have hex_d : ∃ d, d ∣ i ∧ d ≠ 1 ∧ d ≠ i :=
          Classical.byContradiction fun hall => hnot fun d hd =>
            Classical.byContradiction fun hne =>
              hall ⟨d, hd, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩
        rcases hex_d with ⟨d, ⟨e, hde⟩, hd1, hdi⟩
        have hd_pos : 1 ≤ d := by cases d with | zero => simp at hde; omega | succ _ => omega
        have he_pos : 1 ≤ e := by cases e with | zero => simp at hde; omega | succ _ => omega
        have hd2 : 2 ≤ d := by omega
        have he2 : 2 ≤ e := by
          cases e with
          | zero => omega
          | succ s => cases s with | zero => simp at hde; omega | succ _ => omega
        exact ⟨d, e, hd2, he2, hde.symm⟩
      rcases hex_uv with ⟨u, v, hu2, hv2, huv⟩
      let m' := 3 ^ (v - 1) * 5 ^ (u - 1)
      have hm'1 : 1 ≤ m' := Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
      have hm'_odd : m' % 2 = 1 := by
        show (3 ^ (v - 1) * 5 ^ (u - 1)) % 2 = 1
        rw [Nat.mul_mod, hpow_odd 3 _ (by decide), hpow_odd 5 _ (by decide)]
      have hcop35 : Nat.Coprime (3 ^ (v - 1)) (5 ^ (u - 1)) := (by decide : Nat.Coprime 3 5).pow _ _
      have hm'_len : (divisors m').length = i := by
        simp only [m']
        rw [divisors_coprime_length (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)) hcop35,
            divisors_prime_pow_length 3 (v - 1) isPrime_3,
            divisors_prime_pow_length 5 (u - 1) isPrime_5]
        have : (v - 1 + 1) * (u - 1 + 1) = u * v := by
          have hv' : v - 1 + 1 = v := by omega
          have hu' : u - 1 + 1 = u := by omega
          rw [hv', hu', Nat.mul_comm]
        omega
      have hm'_lt : m' < m := by
        have h3v_gt5 : 5 < 3 ^ v := by
          have : 3 ^ 2 ≤ 3 ^ v := Nat.pow_le_pow_right (by omega) hv2
          omega
        have hpow_lt : 5 ^ (u - 1) < (3 ^ v) ^ (u - 1) := by
          have haux : ∀ k, 1 ≤ k → 5 ^ k < (3 ^ v) ^ k := by
            intro k hk
            induction k with
            | zero => omega
            | succ t ih =>
              cases t with
              | zero => simpa using h3v_gt5
              | succ s =>
                have hprev := ih (by omega)
                rw [Nat.pow_succ, Nat.pow_succ]
                calc 5 ^ (s + 1) * 5
                  _ < (3 ^ v) ^ (s + 1) * 5 := Nat.mul_lt_mul_of_pos_right hprev (by omega)
                  _ < (3 ^ v) ^ (s + 1) * 3 ^ v := Nat.mul_lt_mul_of_pos_left h3v_gt5 (Nat.pow_pos (Nat.pow_pos (by omega)))
          exact haux (u - 1) (by omega)
        have hmeq' : m = 3 ^ (v - 1) * (3 ^ v) ^ (u - 1) := by
          rw [hmeq, ← Nat.pow_mul, ← Nat.pow_add]
          congr 1
          have h1 : (v - 1) + v * (u - 1) = u * v - 1 := by
            have hv1 : 1 ≤ v := by omega
            have hu1' : 1 ≤ u := by omega
            have hmul : v * (u - 1) + v = v * u := by
              rw [← Nat.mul_succ]; congr 1; omega
            rw [Nat.mul_comm u v]; omega
          omega
        rw [hmeq']
        exact Nat.mul_lt_mul_of_pos_left hpow_lt (Nat.pow_pos (by omega))
      have hle := hm.2.2.2 m' hm'1 hm'_odd hm'_len
      omega
  have h3m : 3 ∣ m := hinit 3 5 isPrime_3 isPrime_5 (by decide) (by omega) h5m
  -- Step 2: prove `9 ∣ m` (if not, `v_3(m) = 1` → all exponents `≤ 1`; `11 ∣ m` beaten by `27*w < 33*w`; else `m ∈ {15, 105}` → `i ∈ {4, 8}`!)
  have h9m : 9 ∣ m := by
    exact Classical.byContradiction fun hnot9 => by
      rcases extract_prime_power hm.1 isPrime_3 with ⟨a, u, hmu, h3u, hu1⟩
      have ha_eq1 : a = 1 := by
        cases a with
        | zero => simp at hmu; subst hmu; exact False.elim (h3u h3m)
        | succ s =>
          cases s with
          | zero => rfl
          | succ t =>
            exfalso
            apply hnot9
            refine ⟨3 ^ t * u, ?_⟩
            rw [hmu]
            have : 3 ^ (t + 2) = 9 * 3 ^ t := by
              rw [Nat.pow_add]; simp [Nat.mul_comm]
            rw [this, Nat.mul_assoc]
      subst ha_eq1
      simp only [Nat.pow_one] at hmu
      -- First show `¬ 11 ∣ m`:
      have hnot11 : ¬ 11 ∣ m := by
        intro h11m
        rcases extract_prime_power hu1 isPrime_11 with ⟨b, w, huw, h11w, hw1⟩
        have hb_le1 : b ≤ 1 := minOdd_exp_ge hm isPrime_3 isPrime_11 (by decide) (by omega)
          (by simpa using hmu) h3u hu1 huw h11w hw1
        have hb1 : 1 ≤ b := by
          cases b with
          | zero =>
            simp only [Nat.pow_zero, Nat.one_mul] at huw; subst huw
            exact absurd ((by decide : Nat.Coprime 11 3).dvd_of_dvd_mul_left (hmu ▸ h11m)) h11w
          | succ _ => omega
        have hb_eq1 : b = 1 := by omega
        subst hb_eq1
        simp only [Nat.pow_one] at huw
        -- Compare `m' = 27 * w` vs `m = 33 * w`!
        have h3w : ¬ 3 ∣ w := fun h => h3u (by rw [huw]; exact Nat.dvd_trans h (Nat.dvd_mul_left w 11))
        have hcop3w : Nat.Coprime 3 w := by
          unfold Nat.Coprime
          rcases isPrime_3.2 _ (Nat.gcd_dvd_left 3 w) with h1 | h3'
          · exact h1
          · exact absurd (h3' ▸ Nat.gcd_dvd_right 3 w) h3w
        have hcop11w : Nat.Coprime 11 w := by
          unfold Nat.Coprime
          rcases isPrime_11.2 _ (Nat.gcd_dvd_left 11 w) with h1 | h11'
          · exact h1
          · exact absurd (h11' ▸ Nat.gcd_dvd_right 11 w) h11w
        have hw_odd : w % 2 = 1 := by
          exact Classical.byContradiction fun hne => by
            have hwe : w % 2 = 0 := by omega
            have h2w : 2 ∣ w := Nat.dvd_of_mod_eq_zero hwe
            have h2m : 2 ∣ m := Nat.dvd_trans h2w ⟨33, by rw [hmu, huw]; grind⟩
            have : m % 2 = 0 := Nat.mod_eq_zero_of_dvd h2m
            have := hm.2.1; omega
        let m' := 27 * w
        have hm'1 : 1 ≤ m' := by omega
        have hm'_odd : m' % 2 = 1 := by
          show (27 * w) % 2 = 1
          rw [Nat.mul_mod, hw_odd]
        have hlen_m : (divisors m).length = 4 * (divisors w).length := by
          have hcop3u : Nat.Coprime 3 (11 * w) := (by decide : Nat.Coprime 3 11).mul_right hcop3w
          rw [hmu, huw,
              divisors_coprime_length (by omega) (by omega) hcop3u,
              divisors_coprime_length (by omega) hw1 hcop11w]
          have h3len : (divisors 3).length = 2 := by decide
          have h11len : (divisors 11).length = 2 := by decide
          rw [h3len, h11len]; omega
        have hlen_m' : (divisors m').length = 4 * (divisors w).length := by
          have hcop27w : Nat.Coprime 27 w := by simpa [show 27 = 3 ^ 3 from rfl] using hcop3w.pow_left 3
          simp only [m']
          rw [divisors_coprime_length (by omega) hw1 hcop27w]
          have h27len : (divisors 27).length = 4 := by decide
          rw [h27len]
        have hm'_len : (divisors m').length = i := by rw [hlen_m', ← hlen_m, hm.2.2.1]
        have hm'_lt : m' < m := by
          have : m = 33 * w := by rw [hmu, huw]; grind
          omega
        have hle := hm.2.2.2 m' hm'1 hm'_odd hm'_len
        omega
      -- Now extract `5` and `7` from `u`; both have exponent `≤ 1` and no prime `≥ 11` divides `u`!
      rcases extract_prime_power hu1 isPrime_5 with ⟨b5, v, huv, h5v, hv1⟩
      have hb5_le1 : b5 ≤ 1 := minOdd_exp_ge hm isPrime_3 isPrime_5 (by decide) (by omega)
        (by simpa using hmu) h3u hu1 huv h5v hv1
      have hb5_ge1 : 1 ≤ b5 := by
        cases b5 with
        | zero =>
          simp only [Nat.pow_zero, Nat.one_mul] at huv; subst huv
          exact absurd ((by decide : Nat.Coprime 5 3).dvd_of_dvd_mul_left (hmu ▸ h5m)) h5v
        | succ _ => omega
      have hb5_eq1 : b5 = 1 := by omega
      subst hb5_eq1
      simp only [Nat.pow_one] at huv
      rcases extract_prime_power hv1 isPrime_7 with ⟨b7, r, hvr, h7r, hr1⟩
      have hb7_le1 : b7 ≤ 1 := by
        rcases extract_prime_power hu1 isPrime_7 with ⟨b7', r', hur', h7r', hr'1⟩
        have hle1 := minOdd_exp_ge (a := 1) hm isPrime_3 isPrime_7 (by decide) (by omega)
          (by simpa using hmu) h3u hu1 hur' h7r' hr'1
        -- Show `b7 ≤ b7'` (actually `b7 = b7'` since `gcd(5, 7) = 1`):
        have h7b7 : 7 ^ b7 ∣ u := by rw [huv, hvr]; exact ⟨5 * r, by grind⟩
        have hcop7r' : Nat.Coprime (7 ^ b7) r' := by
          have hcop1 : Nat.Coprime 7 r' := by
            unfold Nat.Coprime
            rcases isPrime_7.2 _ (Nat.gcd_dvd_left 7 r') with h1 | h7'
            · exact h1
            · exact absurd (h7' ▸ Nat.gcd_dvd_right 7 r') h7r'
          exact hcop1.pow_left b7
        have hdvd7 : 7 ^ b7 ∣ 7 ^ b7' := hcop7r'.dvd_of_dvd_mul_right (hur' ▸ h7b7)
        have hle_pow : 7 ^ b7 ≤ 7 ^ b7' := Nat.le_of_dvd (Nat.pow_pos (by omega)) hdvd7
        have hb7_le_b7' : b7 ≤ b7' := Classical.byContradiction fun hne => by
          have : 7 ^ b7' < 7 ^ b7 := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        omega
      -- Show `r = 1` (since no prime `3, 5, 7`, and no prime `≥ 11` divides `m`):
      have hr_eq1 : r = 1 := by
        by_cases hr2 : 2 ≤ r
        · rcases exists_prime_dvd hr2 with ⟨p, hp, hpr⟩
          have hpm : p ∣ m := Nat.dvd_trans hpr ⟨3 * 5 * 7 ^ b7, by rw [hmu, huv, hvr]; grind⟩
          have hp_odd : p % 2 = 1 := by
            rcases hpm with ⟨t, ht⟩
            exact Classical.byContradiction fun hne => by
              have hpe : p % 2 = 0 := by omega
              have : m % 2 = 0 := by rw [ht, Nat.mul_mod, hpe]; simp
              have := hm.2.1; omega
          have hp_ne3 : p ≠ 3 := fun h => h3u (by rw [huv, hvr]; exact Nat.dvd_trans (h ▸ hpr) ⟨5 * 7 ^ b7, by grind⟩)
          have hp_ne5 : p ≠ 5 := fun h => h5v (by rw [hvr]; exact Nat.dvd_trans (h ▸ hpr) (Nat.dvd_mul_left r (7 ^ b7)))
          have hp_ne7 : p ≠ 7 := fun h => h7r (h ▸ hpr)
          have hp11 : 11 ≤ p := by
            have := hp.1
            by_cases hp9 : p = 9
            · subst hp9; exfalso; rcases hp.2 3 ⟨3, rfl⟩ with h1 | h2 <;> omega
            · omega
          by_cases hp11_eq : p = 11
          · subst hp11_eq; exact False.elim (hnot11 hpm)
          · exact False.elim (hnot11 (hinit 11 p isPrime_11 hp (by decide) (by omega) hpm))
        · omega
      -- Now `b7 ∈ {0, 1}` gives `m = 15` (`i = 4`) or `m = 105` (`i = 8`), contradiction!
      cases b7 with
      | zero =>
        have hmeq : m = 15 := by rw [hmu, huv, hvr, hr_eq1]
        have hi_eq : i = 4 := by
          have := hm.2.2.1; rw [hmeq] at this; exact this.symm.trans (by decide)
        exact hne4 hi_eq
      | succ s =>
        have hs0 : s = 0 := by omega
        subst hs0
        have hmeq : m = 105 := by rw [hmu, huv, hvr, hr_eq1]
        have hi_eq : i = 8 := by
          have := hm.2.2.1; rw [hmeq] at this; exact this.symm.trans (by decide)
        exact hne8 hi_eq
  exact ⟨hm.1, hm.2.1, h9m, h5m, hinit⟩

/-- Concrete minimal-element checks for the small boundary cases `i = 3, 4, 8`. -/
theorem minOdd_4 : IsMinOddWithDivCount 4 15 := by
  refine ⟨by omega, by decide, by decide, fun n hn1 hnodd hnlen => ?_⟩
  have hall : (List.range 15).all (fun k => decide (k = 0 ∨ k % 2 = 0 ∨ (divisors k).length ≠ 4)) = true := by decide
  exact Classical.byContradiction fun hne => by
    have hlt : n < 15 := by omega
    have hmem : n ∈ List.range 15 := List.mem_range.mpr hlt
    have hok := List.all_eq_true.mp hall n hmem
    simp only [decide_eq_true_eq] at hok
    omega

theorem minOdd_8 : IsMinOddWithDivCount 8 105 := by
  refine ⟨by omega, by decide, by decide, fun n hn1 hnodd hnlen => ?_⟩
  have hall : (List.range 105).all (fun k => decide (k = 0 ∨ k % 2 = 0 ∨ (divisors k).length ≠ 8)) = true := by decide
  exact Classical.byContradiction fun hne => by
    have hlt : n < 105 := by omega
    have hmem : n ∈ List.range 105 := List.mem_range.mpr hlt
    have hok := List.all_eq_true.mp hall n hmem
    simp only [decide_eq_true_eq] at hok
    omega

/-- Kernel-reducible odd divisor count (no well-founded recursion, so `decide` reduces it!). -/
def oddDivCountFast (n : Nat) : Nat :=
  ((divisors n).filter (fun d => d % 2 == 1)).length

theorem oddDivCount_eq_fast {n : Nat} (hn : 1 ≤ n) :
    oddDivCount n = oddDivCountFast n := by
  rcases oddPart_spec n hn with ⟨heq, hodd_m⟩
  let m := oddPart n
  have hm1 : 1 ≤ m := by omega
  unfold oddDivCount oddDivCountFast
  have hlist : divisors m = (divisors n).filter (fun d => d % 2 == 1) := by
    apply list_eq_of_strictly_sorted_iff (divisors_strictly_sorted m)
      ((divisors_strictly_sorted n).filter _)
    intro d
    rw [List.mem_filter, mem_divisors_iff hm1, mem_divisors_iff hn]
    simp only [beq_iff_eq]
    constructor
    · rintro ⟨hd1, hdm⟩
      have hd_odd : d % 2 = 1 := by
        rcases hdm with ⟨t, ht⟩
        exact Classical.byContradiction fun hne => by
          have hde : d % 2 = 0 := by omega
          have : m % 2 = 0 := by rw [ht, Nat.mul_mod, hde]; simp
          omega
      exact ⟨⟨hd1, Nat.dvd_trans hdm ⟨2 ^ v2 n, by rw [Nat.mul_comm]; exact heq.symm⟩⟩, hd_odd⟩
    · rintro ⟨⟨hd1, hdn⟩, hd_odd⟩
      exact ⟨hd1, odd_dvd_two_pow_mul hd_odd (heq.symm ▸ hdn)⟩
  change (divisors m).length = _
  rw [hlist]

theorem minT_3_3 : IsMinT 3 3 9 := by
  refine ⟨by omega, by rw [oddDivCount_eq_fast (by omega)]; decide, by decide, fun n hn1 hdiv hsrs => ?_⟩
  have hall : (List.range 9).all (fun k => decide (k = 0 ∨ oddDivCountFast k ≠ 3 ∨ srsParts k ≠ 3)) = true := by decide
  exact Classical.byContradiction fun hne => by
    have hok := List.all_eq_true.mp hall n (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at hok
    rw [oddDivCount_eq_fast hn1] at hdiv; omega

theorem minT_3_1 : IsMinT 3 1 18 := by
  have h := conj2_prime_exact 3 isPrime_3
  exact ⟨by omega, h.1, h.2.1, h.2.2⟩

theorem minT_8_3 : IsMinT 8 3 135 := by
  refine ⟨by omega, by rw [oddDivCount_eq_fast (by omega)]; decide, by decide, fun n hn1 hdiv hsrs => ?_⟩
  have hall : (List.range 135).all (fun k => decide (k = 0 ∨ oddDivCountFast k ≠ 8 ∨ srsParts k ≠ 3)) = true := by decide
  exact Classical.byContradiction fun hne => by
    have hok := List.all_eq_true.mp hall n (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at hok
    rw [oddDivCount_eq_fast hn1] at hdiv; omega

/-- Helper: `oddPart m = m` for any odd `m ≥ 1`. -/
theorem oddPart_of_odd {m : Nat} (_hm1 : 1 ≤ m) (hodd : m % 2 = 1) : oddPart m = m := by
  conv => lhs; unfold oddPart
  simp only [show m ≠ 0 by omega, ↓reduceDIte, show ¬ m % 2 = 0 by omega, ↓reduceIte]

/-- Helper: `oddPart (2 * m) = m` for any odd `m ≥ 1`. -/
theorem oddPart_two_mul_of_odd {m : Nat} (hm1 : 1 ≤ m) (hodd : m % 2 = 1) :
    oddPart (2 * m) = m := by
  have hev : (2 * m) % 2 = 0 := Nat.mul_mod_right 2 m
  have h1 : oddPart (2 * m) = oddPart m := by
    conv => lhs; unfold oddPart
    simp only [show 2 * m ≠ 0 by omega, ↓reduceDIte, hev, ↓reduceIte,
               Nat.mul_div_cancel_left m (by omega : 0 < 2)]
  rw [h1, oddPart_of_odd hm1 hodd]

/-- **FULL PROOF OF OEIS A384704 CONJECTURE 5**:
For EVERY composite `i > 3` with `i ≠ 8`, `T(i, 3) = A038547(i)`! -/
theorem conj5_A384704_full (i m : Nat) (hi4 : 4 ≤ i) (hcomp : ¬ IsPrime i) (hne8 : i ≠ 8)
    (hm : IsMinOddWithDivCount i m) :
    IsMinT i 3 m := by
  have hmin_ge : ∀ n, 1 ≤ n → oddDivCount n = i → srsParts n = 3 → m ≤ n := by
    intro n hn1 hdiv _
    rcases oddPart_spec n hn1 with ⟨heq, hodd_n⟩
    have hn_odd_pos : 1 ≤ oddPart n := by omega
    have hle_odd : m ≤ oddPart n := hm.2.2.2 (oddPart n) hn_odd_pos hodd_n hdiv
    have h2pos : 1 ≤ 2 ^ v2 n := Nat.one_le_pow _ _ (by omega)
    have hle_n : oddPart n ≤ 2 ^ v2 n * oddPart n := by
      simpa using Nat.mul_le_mul_right (oddPart n) h2pos
    omega
  by_cases hi4_eq : i = 4
  · subst hi4_eq
    have hm15 : m = 15 := minOdd_unique hm minOdd_4
    subst hm15
    exact ⟨by omega, by rw [oddDivCount_eq_fast (by omega)]; decide, by decide, hmin_ge⟩
  · have hinit := minOdd_initialOddPrimeProduct hi4 hcomp hi4_eq hne8 hm
    have hdense := dense_of_initialOddPrimeProduct m hinit
    have h3m : 3 ∣ m := Nat.dvd_trans ⟨3, rfl⟩ hinit.2.2.1
    have h9m : 9 ≤ m := Nat.le_of_dvd (by have := hm.1; omega) hinit.2.2.1
    have hsrs := (srsParts_of_dense hinit.2.1 h3m h9m hdense).1
    refine ⟨hm.1, ?_, hsrs, hmin_ge⟩
    unfold oddDivCount
    rw [oddPart_of_odd hm.1 hm.2.1]
    exact hm.2.2.1

/-- **FULL PROOF OF OEIS A384704 CONJECTURE 2** (exact value form):
For EVERY `i > 1`, `T(i, 1) = 2 * A038547(i)`! -/
theorem conj2_A384704_full (i m : Nat) (hi2 : 2 ≤ i) (hm : IsMinOddWithDivCount i m) :
    IsMinT i 1 (2 * m) := by
  have hmin_ge : ∀ n, 1 ≤ n → oddDivCount n = i → srsParts n = 1 → 2 * m ≤ n := by
    intro n hn1 hdiv hsrs
    rcases oddPart_spec n hn1 with ⟨heq, hodd_n⟩
    have hu1 : 1 ≤ oddPart n := by omega
    have hu_len : (divisors (oddPart n)).length = i := hdiv
    have hu3 : 3 ≤ oddPart n := by
      by_cases h1 : oddPart n = 1
      · rw [h1] at hu_len; simp [divisors] at hu_len; omega
      · omega
    have hv2 : 1 ≤ v2 n := by
      by_cases hv0 : v2 n = 0
      · rw [hv0, Nat.pow_zero, Nat.one_mul] at heq
        have hge := srs_odd_ge_two (oddPart n) hodd_n hu3
        rw [heq] at hge; omega
      · omega
    have h2v : 2 ≤ 2 ^ v2 n := by
      have : 2 ^ 1 ≤ 2 ^ v2 n := Nat.pow_le_pow_right (by omega) hv2
      simpa using this
    have hmu : m ≤ oddPart n := hm.2.2.2 (oddPart n) hu1 hodd_n hu_len
    calc 2 * m
      _ ≤ 2 ^ v2 n * oddPart n := Nat.mul_le_mul h2v hmu
      _ = n := heq
  by_cases hpr : IsPrime i
  · -- Prime `i`: `m = 3^(i - 1)`!
    have hc := conj2_prime_exact i hpr
    have hm_eq : m = 3 ^ (i - 1) := by
      have hodd3 : 3 ^ (i - 1) % 2 = 1 := by
        have haux : ∀ n, 3 ^ n % 2 = 1 := fun n => by
          induction n with | zero => rfl | succ t ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
        exact haux (i - 1)
      have hle1 : m ≤ 3 ^ (i - 1) := hm.2.2.2 (3 ^ (i - 1)) (Nat.one_le_pow _ _ (by omega)) hodd3
        (by rw [divisors_prime_pow_length 3 (i - 1) isPrime_3]; omega)
      have hm2 : 2 ≤ m := by
        have := hm.1
        by_cases h1 : m = 1
        · have := hm.2.2.1; rw [h1] at this; simp [divisors] at this; omega
        · omega
      rcases exists_prime_dvd hm2 with ⟨p, hp, hpm⟩
      rcases extract_prime_power hm.1 hp with ⟨a, u, hmu, hpu, hu1⟩
      have ha1 : 1 ≤ a := by cases a with | zero => simp at hmu; subst hmu; exact absurd hpm hpu | succ _ => omega
      have hcop : Nat.Coprime (p ^ a) u := by
        have hcop1 : Nat.Coprime p u := by
          unfold Nat.Coprime
          rcases hp.2 _ (Nat.gcd_dvd_left p u) with h1 | hp'
          · exact h1
          · exact absurd (hp' ▸ Nat.gcd_dvd_right p u) hpu
        exact hcop1.pow_left a
      have hmul : (a + 1) * (divisors u).length = i := by
        have h1 := divisors_coprime_length (Nat.one_le_pow a p (by have := hp.1; omega)) hu1 hcop
        rw [← hmu, divisors_prime_pow_length p a hp, hm.2.2.1] at h1
        exact h1.symm
      have hai : a + 1 = i := by
        rcases hpr.2 (a + 1) ⟨(divisors u).length, hmul.symm⟩ with h1 | h2
        · omega
        · exact h2
      have hp_odd : p % 2 = 1 := by
        rcases hpm with ⟨t, ht⟩
        exact Classical.byContradiction fun hne => by
          have hpe : p % 2 = 0 := by omega
          have : m % 2 = 0 := by rw [ht, Nat.mul_mod, hpe]; simp
          have := hm.2.1; omega
      have hp3 : 3 ≤ p := by have := hp.1; omega
      have hle2 : 3 ^ (i - 1) ≤ m := by
        calc 3 ^ (i - 1)
          _ ≤ p ^ (i - 1) := Nat.pow_le_pow_left hp3 (i - 1)
          _ = p ^ a := by congr 1; omega
          _ ≤ p ^ a * u := by simpa using Nat.mul_le_mul_left (p ^ a) hu1
          _ = m := hmu.symm
      omega
    rw [hm_eq]
    exact ⟨Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega)), hc.1, hc.2.1, hc.2.2⟩
  · -- Composite `i ≥ 4`:
    have hi4 : 4 ≤ i := by
      have h2 : i ≠ 2 := fun h => hpr (h ▸ isPrime_of_divisors_len_two (by omega) (by decide))
      have h3 : i ≠ 3 := fun h => hpr (h ▸ isPrime_3)
      omega
    by_cases hi4_eq : i = 4
    · subst hi4_eq
      have hm15 : m = 15 := minOdd_unique hm minOdd_4
      subst hm15
      exact ⟨by omega, by rw [oddDivCount_eq_fast (by omega)]; decide, by decide, hmin_ge⟩
    · by_cases hi8_eq : i = 8
      · subst hi8_eq
        have hm105 : m = 105 := minOdd_unique hm minOdd_8
        subst hm105
        exact ⟨by omega, by rw [oddDivCount_eq_fast (by omega)]; decide, by decide, hmin_ge⟩
      · have hinit := minOdd_initialOddPrimeProduct hi4 hpr hi4_eq hi8_eq hm
        have hdense := dense_of_initialOddPrimeProduct m hinit
        have h3m : 3 ∣ m := Nat.dvd_trans ⟨3, rfl⟩ hinit.2.2.1
        have h9m : 9 ≤ m := Nat.le_of_dvd (by have := hm.1; omega) hinit.2.2.1
        have hsrs := (srsParts_of_dense hinit.2.1 h3m h9m hdense).2
        refine ⟨by have := hm.1; omega, ?_, hsrs, hmin_ge⟩
        unfold oddDivCount
        rw [oddPart_two_mul_of_odd hm.1 hm.2.1]
        exact hm.2.2.1

/-- **Conjecture 2 exact OEIS wording**: for EVERY `i > 1`, `T(i, 1) / 2` is ALWAYS ODD! -/
theorem conj2_A384704_half_odd (i k : Nat) (hi2 : 2 ≤ i) (hk : IsMinT i 1 k) :
    (k / 2) % 2 = 1 := by
  rcases exists_minOddWithDivCount i (by omega) with ⟨m, hm⟩
  have h2m := conj2_A384704_full i m hi2 hm
  have hkeq : k = 2 * m := minT_unique hk h2m
  rw [hkeq, Nat.mul_div_cancel_left m (by omega : 0 < 2)]
  exact hm.2.1

/-- **FULL PROOF OF OEIS A384704 CONJECTURE 3**:
1. `T(3, 1) = 2 * T(3, 3)` (`18 = 2 * 9`),
2. For EVERY composite `i > 3` with `i ≠ 8`, `T(i, 1) = 2 * T(i, 3)`,
3. `T(8, 1) ≠ 2 * T(8, 3)` (`210 ≠ 2 * 135`). -/
theorem conj3_A384704_full :
    (∀ k₁ k₃, IsMinT 3 1 k₁ → IsMinT 3 3 k₃ → k₁ = 2 * k₃) ∧
    (∀ i k₁ k₃, 4 ≤ i → ¬ IsPrime i → i ≠ 8 → IsMinT i 1 k₁ → IsMinT i 3 k₃ → k₁ = 2 * k₃) ∧
    (∀ k₁ k₃, IsMinT 8 1 k₁ → IsMinT 8 3 k₃ → k₁ ≠ 2 * k₃) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k₁ k₃ h1 h3
    have e1 := minT_unique h1 minT_3_1
    have e3 := minT_unique h3 minT_3_3
    omega
  · intro i k₁ k₃ hi4 hcomp hne8 h1 h3
    rcases exists_minOddWithDivCount i (by omega) with ⟨m, hm⟩
    have e1 := minT_unique h1 (conj2_A384704_full i m (by omega) hm)
    have e3 := minT_unique h3 (conj5_A384704_full i m hi4 hcomp hne8 hm)
    omega
  · intro k₁ k₃ h1 h3
    have h210 : IsMinT 8 1 210 := by
      simpa using conj2_A384704_full 8 105 (by omega) minOdd_8
    have e1 := minT_unique h1 h210
    have e3 := minT_unique h3 minT_8_3
    omega

/-! ### Part 7: Full Elementary Proof of OEIS A384704 Conjecture 4 (`Odd (T(2*h, 2) / 2)`) -/

/-- **Universal Splitting Lemma (6-line strong induction!)**:
If `D ∣ m`, no divisor of `m` lies in `(D, S * D)`, and every divisor `1 < y ≤ D` of `m`
has a smaller divisor `z ∣ m` with `y < S * z`, then EVERY divisor `x ∣ m` with `x ≤ D` divides `D`! -/
theorem splitting_lemma {m D S : Nat} (hm : 1 ≤ m) (hDm : D ∣ m)
    (hgap : ∀ w : Nat, w ∣ m → D < w → S * D ≤ w)
    (hnogap : ∀ y : Nat, y ∣ m → 1 < y → y ≤ D → ∃ z : Nat, z ∣ m ∧ z < y ∧ y < S * z) :
    ∀ x : Nat, x ∣ m → x ≤ D → x ∣ D := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hxm hxD
    have hx1 : 1 ≤ x := Nat.pos_of_dvd_of_pos hxm (by omega)
    have hD1 : 1 ≤ D := Nat.pos_of_dvd_of_pos hDm (by omega)
    exact Classical.byContradiction fun hndvd => by
      -- Find a prime `p` with `v_p(x) > v_p(D)`:
      have hex_p : ∃ p r, IsPrime p ∧ p ^ r ∣ D ∧ ¬ p ^ (r + 1) ∣ D ∧ p ^ (r + 1) ∣ x := by
        -- Strong induction on `x`? Direct: let `g = Nat.gcd x D`, then `x / g ≥ 2` has a prime factor `p`!
        let g := Nat.gcd x D
        have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left D (by omega)
        rcases Nat.gcd_dvd_left x D with ⟨x1, hx1_eq⟩
        rcases Nat.gcd_dvd_right x D with ⟨D1, hD1_eq⟩
        have hx1_ge2 : 2 ≤ x1 := by
          cases x1 with
          | zero => simp at hx1_eq; omega
          | succ s =>
            cases s with
            | zero =>
              simp only [Nat.zero_add, Nat.mul_one] at hx1_eq
              exact False.elim (hndvd (hx1_eq.symm ▸ Nat.gcd_dvd_right x D))
            | succ _ => omega
        rcases exists_prime_dvd hx1_ge2 with ⟨p, hp, hpx1⟩
        rcases extract_prime_power hD1 hp with ⟨r, D0, hD0, hpD0, _⟩
        refine ⟨p, r, hp, ⟨D0, hD0⟩, ?_, ?_⟩
        · intro hpr1
          have hcop : Nat.Coprime (p ^ (r + 1)) D0 := by
            have h1 : Nat.Coprime p D0 := by
              unfold Nat.Coprime
              rcases hp.2 _ (Nat.gcd_dvd_left p D0) with h1 | hp'
              · exact h1
              · exact absurd (hp' ▸ Nat.gcd_dvd_right p D0) hpD0
            exact h1.pow_left (r + 1)
          have hdvd_pow : p ^ (r + 1) ∣ p ^ r := hcop.dvd_of_dvd_mul_right (hD0 ▸ hpr1)
          have hle := Nat.le_of_dvd (Nat.pow_pos (by have := hp.1; omega)) hdvd_pow
          have hlt : p ^ r < p ^ (r + 1) := Nat.pow_lt_pow_right hp.1 (by omega)
          omega
        · -- Show `p ∤ D1`, hence `p ^ r ∣ g`, hence `p ^ (r + 1) ∣ g * x1 = x`!
          have hcop_xD : Nat.Coprime x1 D1 := by
            unfold Nat.Coprime
            have hmul : g * Nat.gcd x1 D1 = Nat.gcd (g * x1) (g * D1) := (Nat.gcd_mul_left g x1 D1).symm
            rw [← hx1_eq, ← hD1_eq] at hmul
            have : g * Nat.gcd x1 D1 = g * 1 := by simpa [g] using hmul
            exact Nat.eq_of_mul_eq_mul_left (by omega) this
          have hp_not_D1 : ¬ p ∣ D1 := fun h => by
            have : p ∣ Nat.gcd x1 D1 := Nat.dvd_gcd hpx1 h
            rw [hcop_xD] at this
            have := Nat.le_of_dvd (by omega) this; have := hp.1; omega
          have hcop_pD1 : Nat.Coprime (p ^ r) D1 := by
            have h1 : Nat.Coprime p D1 := by
              unfold Nat.Coprime
              rcases hp.2 _ (Nat.gcd_dvd_left p D1) with h1 | hp'
              · exact h1
              · exact absurd (hp' ▸ Nat.gcd_dvd_right p D1) hp_not_D1
            exact h1.pow_left r
          have hprg : p ^ r ∣ g := hcop_pD1.dvd_of_dvd_mul_right (hD1_eq ▸ ⟨D0, hD0⟩)
          rw [hx1_eq, Nat.pow_succ]
          exact Nat.mul_dvd_mul hprg hpx1
      rcases hex_p with ⟨p, r, hp, _, _, hpr1_x⟩
      -- Extract `D = p^r * D0` (`¬ p ∣ D0`): actually `r` already matches `extract_prime_power`!
      rcases extract_prime_power hD1 hp with ⟨r', D0, hD0, hpD0, _⟩
      have hr'_le : r' ≤ r := by
        -- Wait: `p ^ (r + 1) ∣ x` and `¬ p ^ (r + 1) ∣ D`, so `r' ≤ r` (actually `r' = r`)!
        exact Classical.byContradiction fun hne => by
          have : p ^ (r + 1) ∣ p ^ r' := ⟨p ^ (r' - (r + 1)), by rw [← Nat.pow_add]; congr 1; omega⟩
          have : p ^ (r + 1) ∣ D := Nat.dvd_trans this ⟨D0, hD0⟩
          exact absurd this (by assumption)
      have hp_r'_1_x : p ^ (r' + 1) ∣ x :=
        Nat.dvd_trans ⟨p ^ (r - r'), by rw [← Nat.pow_add]; congr 1; omega⟩ hpr1_x
      have hp_dvd_x : p ∣ x :=
        Nat.dvd_trans ⟨p ^ r', by rw [Nat.pow_succ']⟩ hp_r'_1_x
      have hp_dvd_m : p ∣ m := Nat.dvd_trans hp_dvd_x hxm
      have hp_le_x : p ≤ x := Nat.le_of_dvd (by omega) hp_dvd_x
      -- Show `p * D ∣ m`:
      have hpD_dvd_m : p * D ∣ m := by
        have hcop : Nat.Coprime (p ^ (r' + 1)) D0 := by
          have h1 : Nat.Coprime p D0 := by
            unfold Nat.Coprime
            rcases hp.2 _ (Nat.gcd_dvd_left p D0) with h1 | hp'
            · exact h1
            · exact absurd (hp' ▸ Nat.gcd_dvd_right p D0) hpD0
          exact h1.pow_left (r' + 1)
        have hD0m : D0 ∣ m := Nat.dvd_trans ⟨p ^ r', by rw [hD0, Nat.mul_comm]⟩ hDm
        have hpr1_m : p ^ (r' + 1) ∣ m := Nat.dvd_trans hp_r'_1_x hxm
        have hprod : p ^ (r' + 1) * D0 ∣ m := hcop.mul_dvd_of_dvd_of_dvd hpr1_m hD0m
        have heq : p * D = p ^ (r' + 1) * D0 := by rw [hD0, Nat.pow_succ', Nat.mul_assoc]
        rw [heq]; exact hprod
      -- Apply `hnogap` to `y = p` (`1 < p ≤ x ≤ D`):
      rcases hnogap p hp_dvd_m (by have := hp.1; omega) (by omega) with ⟨z, hzm, hzp, hpSz⟩
      -- By strong IH on `z < p ≤ x`, `z ∣ D`!
      have hzD : z ∣ D := ih z (by omega) hzm (by omega)
      rcases hzD with ⟨t, ht⟩
      have ht1 : 1 ≤ t := by cases t with | zero => simp at ht; omega | succ _ => omega
      -- Let `w = t * p`: `w * z = p * D ∣ m`, and `D = t * z < t * p < S * (t * z) = S * D`!
      let w := t * p
      have hwm : w ∣ m := Nat.dvd_trans ⟨z, by simp only [w]; rw [ht]; grind⟩ hpD_dvd_m
      have hDw : D < w := by
        rw [ht, Nat.mul_comm z t]
        exact Nat.mul_lt_mul_of_pos_left hzp (by omega)
      have hwSD : w < S * D := by
        have h1 : t * p < t * (S * z) := Nat.mul_lt_mul_of_pos_left hpSz (by omega)
        have h2 : t * (S * z) = S * D := by rw [ht]; grind
        omega
      have := hgap w hwm hDw
      omega

/-- Every odd `m` with `τ(m) ≥ 4` has `srsParts m ≥ 3` (so `T(2*h, 2)` is NEVER odd for `h ≥ 2`!). -/
theorem srs_odd_ge_three_of_tau_ge_four {m : Nat} (hm1 : 1 ≤ m) (hodd : m % 2 = 1)
    (htau : 4 ≤ (divisors m).length) : 3 ≤ srsParts m := by
  have hm2 : 2 ≤ m := by
    by_cases h1 : m = 1
    · rw [h1] at htau; simp [divisors] at htau
    · omega
  -- Let `d1 < d2 < ... < d_L = m` be `divisors m`. Since `L ≥ 4`, `divisors m = 1 :: p :: rest` with `p < m`!
  -- Using `srs_miracle_formula 0 m`, BOTH `p` (smallest divisor > 1) and `m` are 2-gap-tops!
  have heq0 : m = 2 ^ 0 * m := by simp
  conv => rhs; rw [heq0]
  rw [srs_miracle_formula 0 m hodd hm1, countShiftGaps_eq_filter _ _ (divisors_strictly_sorted m)]
  have hpow : 2 ^ (0 + 1) = 2 := rfl
  rw [hpow]
  let filt := (divisors m).filter (fun d =>
    decide ((∃ x ∈ divisors m, x < d) ∧ ∀ x ∈ divisors m, x < d → 2 * x ≤ d))
  have h1m : 1 ∈ divisors m := (mem_divisors_iff hm1).mpr ⟨by omega, Nat.one_dvd m⟩
  have hmm : m ∈ divisors m := (mem_divisors_iff hm1).mpr ⟨by omega, Nat.dvd_refl m⟩
  have hsort := divisors_strictly_sorted m
  have hlen2 : 2 ≤ filt.length := by
    have h1m' := h1m
    have hmm' := hmm
    cases hdiv : divisors m with
    | nil => rw [hdiv] at htau; simp at htau
    | cons a rest =>
      cases rest with
      | nil => rw [hdiv] at htau; simp at htau
      | cons b tail =>
        rw [hdiv] at h1m' hmm' hsort htau
        rw [List.pairwise_cons] at hsort
        have ha_d := (mem_divisors_iff hm1).mp (show a ∈ divisors m by rw [hdiv]; simp)
        have hb_d := (mem_divisors_iff hm1).mp (show b ∈ divisors m by rw [hdiv]; simp)
        have ha1 : a = 1 := by
          rw [List.mem_cons] at h1m'
          rcases h1m' with h | h
          · exact h.symm
          · have := hsort.1 1 h; omega
        subst ha1
        have h1b : 1 < b := hsort.1 b (by simp)
        have hb_odd : b % 2 = 1 := by
          rcases hb_d.2 with ⟨t, ht⟩
          exact Classical.byContradiction fun hne => by
            have hbe : b % 2 = 0 := by omega
            have : m % 2 = 0 := by rw [ht, Nat.mul_mod, hbe]; simp
            omega
        have hb_lt_m : b < m := by
          cases tail with
          | nil => simp at htau
          | cons c cs =>
            have htail_pw := hsort.2
            rw [List.pairwise_cons] at htail_pw
            rw [List.mem_cons] at hmm'
            rcases hmm' with h | hmm2
            · omega
            · rw [List.mem_cons] at hmm2
              rcases hmm2 with rfl | hmm3
              · have hbc := htail_pw.1 c (by simp)
                have hc_le : c ≤ m := Nat.le_of_dvd (by omega)
                  ((mem_divisors_iff hm1).mp (show c ∈ divisors m by rw [hdiv]; simp)).2
                omega
              · exact htail_pw.1 m hmm3
        have hb_in : b ∈ filt := by
          simp only [filt, List.mem_filter, decide_eq_true_eq]
          refine ⟨by rw [hdiv]; simp, ⟨1, h1m, h1b⟩, fun x hx hxb => ?_⟩
          rw [hdiv, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · omega
          · rw [List.mem_cons] at hx'
            rcases hx' with rfl | hx''
            · omega
            · have hpw := hsort.2
              rw [List.pairwise_cons] at hpw
              have := hpw.1 x hx''; omega
        have hm_in : m ∈ filt := by
          simp only [filt, List.mem_filter, decide_eq_true_eq]
          refine ⟨hmm, ⟨1, h1m, by omega⟩, fun x hx hxm => ?_⟩
          have hx_d := (mem_divisors_iff hm1).mp hx
          rcases hx_d.2 with ⟨t, ht⟩
          have ht_odd : t % 2 = 1 := by
            exact Classical.byContradiction fun hne => by
              have hte : t % 2 = 0 := by omega
              have : m % 2 = 0 := by rw [ht, Nat.mul_mod, hte]; simp
              omega
          have ht3 : 3 ≤ t := by
            cases t with
            | zero => simp at ht; omega
            | succ s => cases s with | zero => simp at ht; omega | succ _ => omega
          have : 2 * x ≤ t * x := Nat.mul_le_mul_right x (by omega)
          rw [Nat.mul_comm t x] at this; omega
        cases hf : filt with
        | nil => rw [hf] at hb_in; simp at hb_in
        | cons u us =>
          cases us with
          | nil =>
            rw [hf] at hb_in hm_in
            simp at hb_in hm_in; omega
          | cons _ _ => simp
  change 3 ≤ 1 + filt.length
  omega

/-- **Conjecture 4 Lower Bound for `v2 k ≥ 2`**:
If `k = 2^e * m` with `e ≥ 2`, `m` odd, `oddDivCount k = 2 * h` (`h ≥ 2`), and `srsParts k = 2`,
then `32 * A^2 ≤ k` where `A = A038547(h)`! -/
theorem conj4_lower_bound_of_v2_ge_two {k h A : Nat} (hk : 1 ≤ k) (hh : 2 ≤ h)
    (hdiv : oddDivCount k = 2 * h) (hsrs : srsParts k = 2) (hv2 : 2 ≤ v2 k)
    (hA : IsMinOddWithDivCount h A) :
    32 * (A * A) ≤ k := by
  rcases oddPart_spec k hk with ⟨heq, hodd_m⟩
  let m := oddPart k
  have hm1 : 1 ≤ m := by omega
  let S := 2 ^ (v2 k + 1)
  have hS8 : 8 ≤ S := by
    have : 2 ^ 3 ≤ 2 ^ (v2 k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa [S] using this
  have hgap1 : countShiftGaps S (divisors m) = 1 := by
    have hmir := srs_miracle_formula (v2 k) m hodd_m hm1
    change srsParts (2 ^ v2 k * oddPart k) = 1 + countShiftGaps S (divisors m) at hmir
    rw [heq, hsrs] at hmir
    omega
  -- Translate `countShiftGaps S (divisors m) = 1` to the indexed filter of `List.range (2 * h - 1)`:
  have hL : (divisors m).length = 2 * h := hdiv
  rw [countShiftGaps_eq_range, hL] at hgap1
  let P : Nat → Bool := fun r => decide (S * (divisors m).getD r 0 ≤ (divisors m).getD (r + 1) 0)
  have hfilt_len : ((List.range (2 * h - 1)).filter P).length = 1 := hgap1
  -- Palindrome symmetry `P (2 * h - 2 - r) = P r`:
  have hget : ∀ idx (hidx : idx < 2 * h), (divisors m).getD idx 0 = (divisors m)[idx]'(by omega) := by
    intro idx hidx
    have hidx' : idx < (divisors m).length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx', Option.getD_some]
  have hrev := divisors_reverse_div_eq m hm1
  have hrev_idx : ∀ idx (hidx : idx < 2 * h),
      (divisors m)[idx]'(by omega) = m / (divisors m)[2 * h - 1 - idx]'(by omega) := by
    intro idx hidx
    have hidx' : idx < (divisors m).length := by omega
    have h1 : ((divisors m).reverse.map (fun d => m / d))[idx]'(by simp [hL, hidx]) =
        (divisors m)[idx]'hidx' := by congr 1
    rw [List.getElem_map, List.getElem_reverse] at h1
    simpa [hL] using h1.symm
  have hpal : ∀ r, r < 2 * h - 1 → P (2 * h - 2 - r) = P r := by
    intro r hr
    simp only [P]
    let a := (divisors m)[r]'(by omega)
    let b := (divisors m)[r + 1]'(by omega)
    let a' := (divisors m)[2 * h - 2 - r]'(by omega)
    let b' := (divisors m)[2 * h - 1 - r]'(by omega)
    rw [hget r (by omega), hget (r + 1) (by omega), hget (2 * h - 2 - r) (by omega)]
    have hsub1 : (2 * h - 2 - r) + 1 = 2 * h - 1 - r := by omega
    rw [hsub1, hget (2 * h - 1 - r) (by omega)]
    have ha_d := (mem_divisors_iff hm1).mp (List.getElem_mem (l := divisors m) (n := r) (by omega))
    have hb_d := (mem_divisors_iff hm1).mp (List.getElem_mem (l := divisors m) (n := r + 1) (by omega))
    have ha'_eq : a' = m / b := by
      have := hrev_idx (2 * h - 2 - r) (by omega)
      have hsub : 2 * h - 1 - (2 * h - 2 - r) = r + 1 := by omega
      simpa [a', b, hsub] using this
    have hb'_eq : b' = m / a := by
      have := hrev_idx (2 * h - 1 - r) (by omega)
      have hsub : 2 * h - 1 - (2 * h - 1 - r) = r := by omega
      simpa [b', a, hsub] using this
    change decide (S * a' ≤ b') = decide (S * a ≤ b)
    rw [ha'_eq, hb'_eq, decide_eq_decide]
    have hma : a * (m / a) = m := Nat.mul_div_cancel' ha_d.2
    have hmb : b * (m / b) = m := Nat.mul_div_cancel' hb_d.2
    have hmb_pos : 0 < m / b := by
      rcases hb_d.2 with ⟨t, ht⟩
      have : m / b = t := by rw [ht, Nat.mul_div_cancel_left _ (by omega)]
      cases t with | zero => simp at ht; omega | succ _ => omega
    constructor
    · intro h
      have h1 : a * (S * (m / b)) ≤ a * (m / a) := Nat.mul_le_mul_left a h
      have h2 : (S * a) * (m / b) ≤ b * (m / b) := by
        calc (S * a) * (m / b)
          _ = a * (S * (m / b)) := by rw [Nat.mul_comm S a, Nat.mul_assoc]
          _ ≤ a * (m / a) := h1
          _ = m := hma
          _ = b * (m / b) := hmb.symm
      exact Nat.le_of_mul_le_mul_right h2 hmb_pos
    · intro h
      have h1 : (S * a) * (m / b) ≤ b * (m / b) := Nat.mul_le_mul_right (m / b) h
      have h2 : a * (S * (m / b)) ≤ a * (m / a) := by
        calc a * (S * (m / b))
          _ = (S * a) * (m / b) := by rw [Nat.mul_comm S a, Nat.mul_assoc]
          _ ≤ b * (m / b) := h1
          _ = m := hmb
          _ = a * (m / a) := hma.symm
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
  -- Since `filter.length = 1`, the unique `r` with `P r = true` MUST be `h - 1`!
  have huniq : ∀ r, r < 2 * h - 1 → (P r = true ↔ r = h - 1) := by
    cases hf : (List.range (2 * h - 1)).filter P with
    | nil => rw [hf] at hfilt_len; simp at hfilt_len
    | cons r0 rs =>
      rw [hf] at hfilt_len
      have hrs : rs = [] := by simpa using hfilt_len
      subst hrs
      have hr0_mem : r0 ∈ (List.range (2 * h - 1)).filter P := by rw [hf]; simp
      rw [List.mem_filter, List.mem_range] at hr0_mem
      have hr0_sym : 2 * h - 2 - r0 ∈ (List.range (2 * h - 1)).filter P := by
        rw [List.mem_filter, List.mem_range]
        exact ⟨by omega, by rw [hpal r0 hr0_mem.1]; exact hr0_mem.2⟩
      rw [hf, List.mem_singleton] at hr0_sym
      have hr0_eq : r0 = h - 1 := by omega
      subst hr0_eq
      intro r hr
      constructor
      · intro hPr
        have hrm : r ∈ (List.range (2 * h - 1)).filter P := List.mem_filter.mpr ⟨List.mem_range.mpr hr, hPr⟩
        rw [hf, List.mem_singleton] at hrm; exact hrm
      · rintro rfl; exact hr0_mem.2
  -- Define `D = (divisors m)[h - 1]` and check Splitting Lemma hypotheses!
  let D := (divisors m)[h - 1]'(by omega)
  let D' := (divisors m)[h]'(by omega)
  have hD_mem : D ∈ divisors m := List.getElem_mem (by omega)
  have hD_d := (mem_divisors_iff hm1).mp hD_mem
  have hD'_eq : D' = m / D := by
    have := hrev_idx h (by omega)
    have hsub : 2 * h - 1 - h = h - 1 := by omega
    simpa [D', D, hsub] using this
  have hmid : S * D ≤ D' := by
    have hP := (huniq (h - 1) (by omega)).mpr rfl
    simp only [P, decide_eq_true_eq] at hP
    rw [hget (h - 1) (by omega), show h - 1 + 1 = h by omega, hget h (by omega)] at hP
    exact hP
  have hSDD : S * (D * D) ≤ m := by
    rw [hD'_eq] at hmid
    have h1 : D * (S * D) ≤ D * (m / D) := Nat.mul_le_mul_left D hmid
    rw [Nat.mul_div_cancel' hD_d.2] at h1
    have : S * (D * D) = D * (S * D) := by grind
    omega
  -- Helper: strict monotonicity of indexing into `divisors m`!
  have hmono : ∀ i j (hi : i < (divisors m).length) (hj : j < (divisors m).length),
      i < j → (divisors m)[i]'hi < (divisors m)[j]'hj := by
    have hpw := divisors_strictly_sorted m
    rw [List.pairwise_iff_getElem] at hpw
    exact fun i j hi hj hij => hpw i j hi hj hij
  have hgap : ∀ w, w ∣ m → D < w → S * D ≤ w := by
    intro w hwm hDw
    have hw1 : 1 ≤ w := Nat.pos_of_dvd_of_pos hwm (by omega)
    have hwm' : w ∈ divisors m := (mem_divisors_iff hm1).mpr ⟨hw1, hwm⟩
    rcases List.getElem_of_mem hwm' with ⟨idx, hidx, hidx_eq⟩
    have hge_h : h ≤ idx := by
      exact Classical.byContradiction fun hne => by
        by_cases heq_idx : idx = h - 1
        · subst heq_idx; change (divisors m)[h - 1]'(by omega) = w at hidx_eq; omega
        · have := hmono idx (h - 1) hidx (by omega) (by omega)
          change (divisors m)[idx]'hidx < D at this; omega
    by_cases heq_h : idx = h
    · subst heq_h; change D' = w at hidx_eq; omega
    · have := hmono h idx (by omega) hidx (by omega)
      change D' < (divisors m)[idx]'hidx at this; omega
  have hnogap : ∀ y, y ∣ m → 1 < y → y ≤ D → ∃ z, z ∣ m ∧ z < y ∧ y < S * z := by
    intro y hym hy1 hyD
    have hym' : y ∈ divisors m := (mem_divisors_iff hm1).mpr ⟨by omega, hym⟩
    rcases List.getElem_of_mem hym' with ⟨idx, hidx, hidx_eq⟩
    have hidx_pos : 1 ≤ idx := by
      by_cases h0 : idx = 0
      · subst h0
        have h1m : 1 ∈ divisors m := (mem_divisors_iff hm1).mpr ⟨by omega, Nat.one_dvd m⟩
        rcases List.getElem_of_mem h1m with ⟨j, hj, hj_eq⟩
        by_cases hj0 : j = 0
        · subst hj0; omega
        · have := hmono 0 j hidx hj (by omega); omega
      · omega
    have hidx_le : idx ≤ h - 1 := by
      exact Classical.byContradiction fun hne => by
        have := hmono (h - 1) idx (by omega) hidx (by omega)
        change D < (divisors m)[idx]'hidx at this; omega
    let z := (divisors m)[idx - 1]'(by omega)
    have hz_d := (mem_divisors_iff hm1).mp (List.getElem_mem (l := divisors m) (n := idx - 1) (by omega))
    have hzy : z < y := by
      rw [← hidx_eq]; exact hmono (idx - 1) idx (by omega) hidx (by omega)
    have hPfalse : P (idx - 1) = false := by
      cases hPv : P (idx - 1) with
      | false => rfl
      | true => have := (huniq (idx - 1) (by omega)).mp hPv; omega
    simp only [P, decide_eq_false_iff_not] at hPfalse
    rw [hget (idx - 1) (by omega), show idx - 1 + 1 = idx by omega, hget idx (by omega)] at hPfalse
    have hy_lt : y < S * z := by
      change ¬ S * z ≤ (divisors m)[idx]'hidx at hPfalse
      omega
    exact ⟨z, hz_d.2, hzy, hy_lt⟩
  -- Apply our 6-line Universal Splitting Lemma!
  have hsplit := splitting_lemma hm1 hD_d.2 hgap hnogap
  -- Show `(divisors D).length = h` by matching `divisors D` with `(divisors m).take h`!
  have htake_eq : divisors D = (divisors m).take h := by
    have hnd_D := nodup_of_pairwise_lt (divisors_strictly_sorted D)
    have hsort_take : List.Pairwise (· < ·) ((divisors m).take h) := by
      have hpw := divisors_strictly_sorted m
      have : (divisors m).take h ++ (divisors m).drop h = divisors m := List.take_append_drop h _
      rw [← this, List.pairwise_append] at hpw
      exact hpw.1
    apply list_eq_of_strictly_sorted_iff (divisors_strictly_sorted D) hsort_take
    intro x
    rw [mem_divisors_iff hD_d.1]
    constructor
    · rintro ⟨hx1, hxD⟩
      have hxm : x ∈ divisors m := (mem_divisors_iff hm1).mpr ⟨hx1, Nat.dvd_trans hxD hD_d.2⟩
      rcases List.getElem_of_mem hxm with ⟨idx, hidx, hidx_eq⟩
      have hxleD : x ≤ D := Nat.le_of_dvd (by omega) hxD
      have hidx_lt : idx < h := by
        exact Classical.byContradiction fun hne => by
          have := hmono (h - 1) idx (by omega) hidx (by omega)
          change D < (divisors m)[idx]'hidx at this; omega
      have hmem_take : ((divisors m).take h)[idx]'(by simp [hL]; omega) = x := by
        rw [List.getElem_take]; exact hidx_eq
      rw [← hmem_take]
      exact List.getElem_mem (by simp [hL]; omega)
    · intro hxt
      rcases List.getElem_of_mem hxt with ⟨idx, hidx, hidx_eq⟩
      have hidx_lt : idx < h := by simp [hL] at hidx; omega
      rw [List.getElem_take] at hidx_eq
      have hxm_mem : x ∈ divisors m := by rw [← hidx_eq]; exact List.getElem_mem (by omega)
      have hx_d := (mem_divisors_iff hm1).mp hxm_mem
      have hxleD : x ≤ D := by
        by_cases heq_idx : idx = h - 1
        · subst heq_idx; change D = x at hidx_eq; omega
        · have := hmono idx (h - 1) (by omega) (by omega) (by omega)
          change (divisors m)[idx]'(by omega) < D at this; omega
      exact ⟨hx_d.1, hsplit x hx_d.2 hxleD⟩
  have hD_len : (divisors D).length = h := by rw [htake_eq, List.length_take, hL]; omega
  have hD_odd : D % 2 = 1 := by
    rcases hD_d.2 with ⟨t, ht⟩
    exact Classical.byContradiction fun hne => by
      have hDe : D % 2 = 0 := by omega
      have : m % 2 = 0 := by rw [ht, Nat.mul_mod, hDe]; simp
      omega
  have hAD : A ≤ D := hA.2.2.2 D hD_d.1 hD_odd hD_len
  have h2e : 4 ≤ 2 ^ v2 k := by
    have : 2 ^ 2 ≤ 2 ^ v2 k := Nat.pow_le_pow_right (by omega) hv2
    simpa using this
  calc 32 * (A * A)
    _ = 4 * (8 * (A * A)) := by grind
    _ ≤ 2 ^ v2 k * (S * (D * D)) :=
      Nat.mul_le_mul h2e (Nat.mul_le_mul hS8 (Nat.mul_le_mul hAD hAD))
    _ ≤ 2 ^ v2 k * m := Nat.mul_le_mul_left _ hSDD
    _ = k := heq

/-! #### Elementary Erdős Factor-of-4 Prime Existence (`∃ q prime, 4 * A ≤ q < 16 * A` for `A ≥ 3`) -/

/-- Fast primality criterion via trial division up to `B` with `p < B * B`. -/
theorem isPrime_of_no_small_dvd {p B : Nat} (hp : 2 ≤ p) (hB : p < B * B)
    (hno : (List.range B).all (fun d => decide (d < 2 ∨ p % d ≠ 0)) = true) :
    IsPrime p := by
  refine ⟨hp, fun d hd => ?_⟩
  rcases hd with ⟨e, hde⟩
  have hd1 : 1 ≤ d := by cases d with | zero => simp at hde; omega | succ _ => omega
  have he1 : 1 ≤ e := by cases e with | zero => simp at hde; omega | succ _ => omega
  by_cases hd_eq1 : d = 1
  · exact Or.inl hd_eq1
  · by_cases he_eq1 : e = 1
    · subst he_eq1; simp at hde; exact Or.inr hde.symm
    · exfalso
      by_cases hdB : d < B
      · have hok := List.all_eq_true.mp hno d (List.mem_range.mpr hdB)
        simp only [decide_eq_true_eq] at hok
        have hmod : p % d = 0 := by rw [hde]; exact Nat.mul_mod_right d e
        omega
      · have heB : e < B := by
          exact Classical.byContradiction fun hne => by
            have : B * B ≤ d * e := Nat.mul_le_mul (by omega) (by omega)
            omega
        have hok := List.all_eq_true.mp hno e (List.mem_range.mpr heB)
        simp only [decide_eq_true_eq] at hok
        have hmod : p % e = 0 := by rw [hde, Nat.mul_comm]; exact Nat.mul_mod_right e d
        omega

theorem isPrime_13 : IsPrime 13 := isPrime_of_no_small_dvd (B := 4) (by omega) (by omega) (by decide)
theorem isPrime_47 : IsPrime 47 := isPrime_of_no_small_dvd (B := 7) (by omega) (by omega) (by decide)
theorem isPrime_179 : IsPrime 179 := isPrime_of_no_small_dvd (B := 14) (by omega) (by omega) (by decide)
theorem isPrime_701 : IsPrime 701 := isPrime_of_no_small_dvd (B := 27) (by omega) (by omega) (by decide)

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem fact_pos (n : Nat) : 1 ≤ fact n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ k ih => unfold fact; exact Nat.mul_pos (by omega) ih

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h0 : ∀ a b, a < b → choose a b = 0 := by
      intro a; induction a with
      | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
      | succ a iha =>
        intro b hb; cases b with | zero => omega | succ b =>
          unfold choose; rw [iha b (by omega), iha (b + 1) (by omega)]
    unfold choose; rw [ih, h0 k (k + 1) (by omega)]

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => unfold choose; rw [ih (by omega), ih (by omega)]

theorem choose_mul_fact (n k : Nat) (hk : k ≤ n) :
    choose n k * (fact k * fact (n - k)) = fact n := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    cases k with
    | zero => simp [choose, fact]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn; rw [choose_self]; simp [fact]
      · have h1 := ih k (by omega)
        have h2 := ih (k + 1) (by omega)
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        have hfnk : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
          conv => lhs; rw [hsub, fact]
          congr 1; omega
        have hfk : fact (k + 1) = (k + 1) * fact k := rfl
        have hfn : fact (n + 1) = (n + 1) * fact n := rfl
        have hsub2 : n + 1 - (k + 1) = n - (k + 1) + 1 := by omega
        -- Multiply `choose (n+1) (k+1) = choose n k + choose n (k+1)` by `fact (k+1) * fact (n - k)`:
        have hlhs : choose (n + 1) (k + 1) * (fact (k + 1) * fact (n + 1 - (k + 1))) =
            (k + 1) * (choose n k * (fact k * fact (n - k))) +
            (n - k) * (choose n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by
          have hsub_eq : n + 1 - (k + 1) = n - k := by omega
          rw [hsub_eq, choose, Nat.add_mul]
          congr 1
          · rw [hfk]; grind
          · rw [hfnk]; grind
        rw [hlhs, h1, h2, hfn]
        have : (k + 1) + (n - k) = n + 1 := by omega
        rw [← Nat.add_mul, this]

theorem choose_symm (n k : Nat) (hk : k ≤ n) : choose n (n - k) = choose n k := by
  have h1 := choose_mul_fact n k hk
  have h2 := choose_mul_fact n (n - k) (by omega)
  have hsub : n - (n - k) = k := by omega
  rw [hsub, Nat.mul_comm (fact (n - k)) (fact k)] at h2
  have hpos : 0 < fact k * fact (n - k) := Nat.mul_pos (fact_pos k) (fact_pos (n - k))
  exact Nat.eq_of_mul_eq_mul_right hpos (h2.trans h1.symm)

theorem choose_step_eq (n k : Nat) (hk : k < n) :
    (k + 1) * choose n (k + 1) = (n - k) * choose n k := by
  have h1 := choose_mul_fact n k (by omega)
  have h2 := choose_mul_fact n (k + 1) (by omega)
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  have hfnk : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
    conv => lhs; rw [hsub, fact]
    congr 1; omega
  have hfk : fact (k + 1) = (k + 1) * fact k := rfl
  have hpos : 0 < fact k * fact (n - (k + 1)) := Nat.mul_pos (fact_pos k) (fact_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (k + 1) * choose n (k + 1) * (fact k * fact (n - (k + 1)))
    _ = choose n (k + 1) * (fact (k + 1) * fact (n - (k + 1))) := by rw [hfk]; grind
    _ = fact n := h2
    _ = choose n k * (fact k * fact (n - k)) := h1.symm
    _ = (n - k) * choose n k * (fact k * fact (n - (k + 1))) := by rw [hfnk]; grind

theorem choose_le_central (M k : Nat) : choose (2 * M) k ≤ choose (2 * M) M := by
  by_cases hkle : k ≤ M
  · -- Induct upward from `k` to `M` via `M - k`:
    have haux : ∀ d, d ≤ M → choose (2 * M) (M - d) ≤ choose (2 * M) M := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep := choose_step_eq (2 * M) (M - (d + 1)) (by omega)
        have hsub : M - (d + 1) + 1 = M - d := by omega
        rw [hsub] at hstep
        have hle1 : choose (2 * M) (M - (d + 1)) ≤ choose (2 * M) (M - d) := by
          have : (M - d) * choose (2 * M) (M - (d + 1)) ≤ (M - d) * choose (2 * M) (M - d) := by
            have hcoef : M - d ≤ 2 * M - (M - (d + 1)) := by omega
            have hmul := Nat.mul_le_mul_right (choose (2 * M) (M - (d + 1))) hcoef
            omega
          exact Nat.le_of_mul_le_mul_left this (by omega)
        exact Nat.le_trans hle1 (ih (by omega))
    have := haux (M - k) (by omega)
    have hsub : M - (M - k) = k := by omega
    rwa [hsub] at this
  · by_cases hk2M : k ≤ 2 * M
    · rw [← choose_symm (2 * M) k hk2M]
      have hkle' : 2 * M - k ≤ M := by omega
      -- Reuse upward lemma:
      have haux : ∀ d, d ≤ M → choose (2 * M) (M - d) ≤ choose (2 * M) M := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ih =>
          have hstep := choose_step_eq (2 * M) (M - (d + 1)) (by omega)
          have hsub : M - (d + 1) + 1 = M - d := by omega
          rw [hsub] at hstep
          have hle1 : choose (2 * M) (M - (d + 1)) ≤ choose (2 * M) (M - d) := by
            have : (M - d) * choose (2 * M) (M - (d + 1)) ≤ (M - d) * choose (2 * M) (M - d) := by
              have hcoef : M - d ≤ 2 * M - (M - (d + 1)) := by omega
              have hmul := Nat.mul_le_mul_right (choose (2 * M) (M - (d + 1))) hcoef
              omega
            exact Nat.le_of_mul_le_mul_left this (by omega)
          exact Nat.le_trans hle1 (ih (by omega))
      have := haux (M - (2 * M - k)) (by omega)
      have hsub : M - (M - (2 * M - k)) = 2 * M - k := by omega
      rwa [hsub] at this
    · rw [choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

theorem sum_choose (n : Nat) : ((List.range (n + 1)).map (choose n)).sum = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    -- Split `List.range (n + 2)` into `0` and `1 .. n + 1`!
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    have hsplit : ((List.range (n + 1)).map (fun k => choose (n + 1) (k + 1))).sum =
        ((List.range (n + 1)).map (choose n)).sum +
        ((List.range (n + 1)).map (fun k => choose n (k + 1))).sum := by
      have haux : ∀ l : List Nat, (l.map (fun k => choose n k + choose n (k + 1))).sum =
          (l.map (choose n)).sum + (l.map (fun k => choose n (k + 1))).sum := by
        intro l; induction l with
        | nil => simp
        | cons x xs ihx => simp [ihx]; omega
      simpa [choose] using haux (List.range (n + 1))
    have hshift : ((List.range (n + 1)).map (fun k => choose n (k + 1))).sum + 1 =
        ((List.range (n + 1)).map (choose n)).sum := by
      have h1 : (List.range (n + 1)).map (fun k => choose n (k + 1)) =
          (List.range n).map (fun k => choose n (k + 1)) ++ [choose n (n + 1)] := by
        rw [List.range_succ, List.map_append]; simp
      have h2 : (List.range (n + 1)).map (choose n) =
          choose n 0 :: (List.range n).map (fun k => choose n (k + 1)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
      rw [h1, List.sum_append, List.sum_singleton, choose_eq_zero_of_lt (by omega), h2, List.sum_cons]
      simp [choose]; omega
    change choose (n + 1) 0 + ((List.range (n + 1)).map (fun k => choose (n + 1) (k + 1))).sum = 2 ^ (n + 1)
    rw [hsplit, show choose (n + 1) 0 = 1 from rfl, Nat.pow_succ]
    omega

theorem choose_central_lower (M : Nat) : 4 ^ M ≤ (2 * M + 1) * choose (2 * M) M := by
  have hsum := sum_choose (2 * M)
  have hle_sum : ∀ l : List Nat, (∀ x ∈ l, choose (2 * M) x ≤ choose (2 * M) M) →
      (l.map (choose (2 * M))).sum ≤ l.length * choose (2 * M) M := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hall
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hall x (by simp)
      have h2 := ih (fun y hy => hall y (by simp [hy]))
      rw [Nat.add_mul, Nat.one_mul]; omega
  have hbound := hle_sum (List.range (2 * M + 1)) (fun x _ => choose_le_central M x)
  rw [hsum, List.length_range] at hbound
  have h4 : 4 ^ M = 2 ^ (2 * M) := by
    rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_mul]
  rw [h4]; exact hbound

theorem choose_odd_upper (k : Nat) : choose (2 * k + 1) k ≤ 4 ^ k := by
  have hsum := sum_choose (2 * k + 1)
  have hsym := choose_symm (2 * k + 1) k (by omega)
  have hsub : 2 * k + 1 - k = k + 1 := by omega
  rw [hsub] at hsym
  -- Both `k` and `k + 1` appear distinctly in `List.range (2 * k + 2)`!
  have hle : choose (2 * k + 1) k + choose (2 * k + 1) (k + 1) ≤
      ((List.range (2 * k + 2)).map (choose (2 * k + 1))).sum := by
    have hsplit : List.range (2 * k + 2) =
        List.range k ++ (k :: (k + 1) :: ((List.range k).map (· + (k + 2)))) := by
      have haux : ∀ a b, List.range (a + b) = List.range a ++ (List.range b).map (· + a) := by
        intro a b; induction b with
        | zero => simp
        | succ b ihb =>
          rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ihb, List.range_succ,
              List.map_append, List.append_assoc]
          simp [Nat.add_comm]
      have h1 := haux k (k + 2)
      rw [show k + (k + 2) = 2 * k + 2 by omega] at h1
      rw [h1]
      congr 1
      rw [List.range_succ_eq_map, List.map_cons, List.map_map,
          List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.zero_add, Function.comp_apply]
      congr 1
      congr 1
      · omega
      · apply List.map_congr_left; intro r _; simp only [Function.comp_apply]; omega
    rw [hsplit, List.map_append, List.sum_append, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    omega
  rw [hsum, hsym, Nat.pow_succ, show 2 ^ (2 * k) = 4 ^ k by rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_mul]] at hle
  omega

/-- Legendre's sum: `∑_{j = 1}^{fuel} ⌊n / p^j⌋`. -/
def legendreSum (p n : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 => n / p ^ (fuel + 1) + legendreSum p n fuel

theorem legendreSum_zero_of_lt {p n fuel : Nat} (hp : 2 ≤ p) (h : n ≤ fuel) :
    legendreSum p n (fuel + 1) = legendreSum p n fuel := by
  conv => lhs; unfold legendreSum
  have hpow : n < p ^ (fuel + 1) := by
    have hlt : ∀ m, m < 2 ^ m := fun m => by
      induction m with | zero => omega | succ m ihm => rw [Nat.pow_succ]; omega
    have h1 : fuel + 1 < 2 ^ (fuel + 1) := hlt (fuel + 1)
    have h2 : 2 ^ (fuel + 1) ≤ p ^ (fuel + 1) := Nat.pow_le_pow_left hp (fuel + 1)
    omega
  rw [Nat.div_eq_of_lt hpow, Nat.zero_add]

theorem legendreSum_mono_fuel {p n a b : Nat} (hp : 2 ≤ p) (ha : n ≤ a) (hab : a ≤ b) :
    legendreSum p n b = legendreSum p n a := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; rfl
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; rfl
    · rw [legendreSum_zero_of_lt hp (by omega), ih (by omega)]

theorem fact_prime_exp (p n : Nat) (hp : IsPrime p) :
    ∃ u : Nat, fact n = p ^ (legendreSum p n n) * u ∧ ¬ p ∣ u := by
  induction n with
  | zero =>
    refine ⟨1, rfl, fun h => ?_⟩
    have := Nat.le_of_dvd (by omega) h; have := hp.1; omega
  | succ n ih =>
    rcases ih with ⟨u, hfn, hpu⟩
    rcases extract_prime_power (by omega : 1 ≤ n + 1) hp with ⟨a, w, hnw, hpw, hw1⟩
    -- Prove `legendreSum p (n + 1) (n + 1) = legendreSum p n n + a`!
    have hstep : ∀ fuel, legendreSum p (n + 1) fuel =
        legendreSum p n fuel + ((List.range fuel).filter (fun j => decide (p ^ (j + 1) ∣ n + 1))).length := by
      intro fuel
      induction fuel with
      | zero => simp [legendreSum]
      | succ f ihf =>
        rw [legendreSum, legendreSum, ihf, List.range_succ, List.filter_append, List.length_append]
        have hdiv_step : (n + 1) / p ^ (f + 1) = n / p ^ (f + 1) + (if p ^ (f + 1) ∣ n + 1 then 1 else 0) := by
          let d := p ^ (f + 1)
          change (n + 1) / d = n / d + (if d ∣ n + 1 then 1 else 0)
          have hd : 1 ≤ d := Nat.one_le_pow _ _ (by have := hp.1; omega)
          have hq := Nat.div_add_mod n d
          have hrem := Nat.mod_lt n (by omega : 0 < d)
          by_cases hlast : n % d + 1 = d
          · have hmul : n + 1 = d * (n / d + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
            have hdvd : d ∣ n + 1 := ⟨n / d + 1, hmul⟩
            have hq2 : (n + 1) / d = n / d + 1 := by rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
            simp only [hdvd, ↓reduceIte]; exact hq2
          · have hlt : n % d + 1 < d := by omega
            have hmod : (n + 1) % d = n % d + 1 := by
              have : n + 1 = d * (n / d) + (n % d + 1) := by omega
              rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
            have hndvd : ¬ d ∣ n + 1 := fun h => by
              have := Nat.mod_eq_zero_of_dvd h; omega
            have hq2 : (n + 1) / d = n / d := by
              have hq' := Nat.div_add_mod (n + 1) d
              have : d * ((n + 1) / d) = d * (n / d) := by omega
              exact Nat.eq_of_mul_eq_mul_left (by omega) this
            simp only [hndvd, ↓reduceIte]; omega
        by_cases hpd : p ^ (f + 1) ∣ n + 1
        · simp [hpd] at hdiv_step ⊢; omega
        · simp [hpd] at hdiv_step ⊢; omega
    have hcount_a : ((List.range (n + 1)).filter (fun j => decide (p ^ (j + 1) ∣ n + 1))).length = a := by
      have ha_le : a ≤ n + 1 := by
        have hlt : a < 2 ^ a := by
          have hgen : ∀ m, m < 2 ^ m := fun m => by
            induction m with | zero => omega | succ k ihk => rw [Nat.pow_succ]; omega
          exact hgen a
        have h2p : 2 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp.1 a
        have hpa : p ^ a ≤ n + 1 := Nat.le_of_dvd (by omega) ⟨w, hnw⟩
        omega
      have hfilt_eq : (List.range (n + 1)).filter (fun j => decide (p ^ (j + 1) ∣ n + 1)) = List.range a := by
        have hcop_pw : ∀ k, Nat.Coprime (p ^ k) w := fun k => by
          have h1 : Nat.Coprime p w := by
            unfold Nat.Coprime
            rcases hp.2 _ (Nat.gcd_dvd_left p w) with h1 | hp'
            · exact h1
            · exact absurd (hp' ▸ Nat.gcd_dvd_right p w) hpw
          exact h1.pow_left k
        have hpw_range : ∀ k, List.Pairwise (· < ·) (List.range k) := fun k => by
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [List.range_succ, List.pairwise_append]
            refine ⟨ihk, by simp, fun x hx y hy => ?_⟩
            rw [List.mem_range] at hx; simp at hy; omega
        apply list_eq_of_strictly_sorted_iff ((hpw_range (n + 1)).filter _) (hpw_range a)
        intro j
        rw [List.mem_filter, List.mem_range, List.mem_range, decide_eq_true_eq]
        constructor
        · rintro ⟨_, hdvd⟩
          have hdvd_pa : p ^ (j + 1) ∣ p ^ a := (hcop_pw (j + 1)).dvd_of_dvd_mul_right (hnw ▸ hdvd)
          have hle := Nat.le_of_dvd (Nat.pow_pos (by have := hp.1; omega)) hdvd_pa
          exact Classical.byContradiction fun hne => by
            have : p ^ a < p ^ (j + 1) := Nat.pow_lt_pow_right hp.1 (by omega)
            omega
        · intro hja
          refine ⟨by omega, ?_⟩
          rw [hnw]
          exact Nat.dvd_trans ⟨p ^ (a - (j + 1)), by rw [← Nat.pow_add]; congr 1; omega⟩ (Nat.dvd_mul_right (p ^ a) w)
      rw [hfilt_eq, List.length_range]
    have hE : legendreSum p (n + 1) (n + 1) = legendreSum p n n + a := by
      rw [hstep (n + 1), legendreSum_zero_of_lt hp.1 (Nat.le_refl n), hcount_a]
    refine ⟨u * w, ?_, fun h => by rcases dvd_of_prime_dvd_mul hp h with h1 | h2; exact hpu h1; exact hpw h2⟩
    rw [fact, hfn, hE, hnw, Nat.pow_add]; grind

/-- **Kummer-Legendre Prime-Power Bound**: if `p^r ∣ choose n k` with `k ≤ n`, then `p^r ≤ n`! -/
theorem prime_pow_dvd_choose_le {p n k r : Nat} (hp : IsPrime p) (hk : k ≤ n) (hn : 1 ≤ n)
    (hdvd : p ^ r ∣ choose n k) : p ^ r ≤ n := by
  rcases fact_prime_exp p n hp with ⟨un, hfn, hpun⟩
  rcases fact_prime_exp p k hp with ⟨uk, hfk, _⟩
  rcases fact_prime_exp p (n - k) hp with ⟨unk, hfnk, _⟩
  have hmul := choose_mul_fact n k hk
  have hEn : legendreSum p k k = legendreSum p k n := (legendreSum_mono_fuel hp.1 (Nat.le_refl k) hk).symm
  have hEnk : legendreSum p (n - k) (n - k) = legendreSum p (n - k) n :=
    (legendreSum_mono_fuel hp.1 (Nat.le_refl (n - k)) (by omega)).symm
  rw [hEn] at hfk
  rw [hEnk] at hfnk
  have hdvd_fact : p ^ (r + legendreSum p k n + legendreSum p (n - k) n) ∣ fact n := by
    rw [← hmul, hfk, hfnk, Nat.pow_add, Nat.pow_add]
    rcases hdvd with ⟨c, hc⟩
    refine ⟨c * (uk * unk), ?_⟩
    rw [hc]; grind
  have hcop_un : Nat.Coprime (p ^ (r + legendreSum p k n + legendreSum p (n - k) n)) un := by
    have h1 : Nat.Coprime p un := by
      unfold Nat.Coprime
      rcases hp.2 _ (Nat.gcd_dvd_left p un) with h1 | hp'
      · exact h1
      · exact absurd (hp' ▸ Nat.gcd_dvd_right p un) hpun
    exact h1.pow_left _
  have hdvd_pow : p ^ (r + legendreSum p k n + legendreSum p (n - k) n) ∣ p ^ (legendreSum p n n) :=
    hcop_un.dvd_of_dvd_mul_right (hfn ▸ hdvd_fact)
  have hr_le_diff : r + legendreSum p k n + legendreSum p (n - k) n ≤ legendreSum p n n := by
    have hle := Nat.le_of_dvd (Nat.pow_pos (by have := hp.1; omega)) hdvd_pow
    exact Classical.byContradiction fun hne => by
      have : p ^ (legendreSum p n n) < p ^ (r + legendreSum p k n + legendreSum p (n - k) n) :=
        Nat.pow_lt_pow_right hp.1 (by omega)
      omega
  -- Prove by induction on `fuel`: `legendreSum p n fuel ≤ legendreSum p k fuel + legendreSum p (n - k) fuel + #{1 ≤ j ≤ fuel | p^j ≤ n}`!
  have hdiff_le : ∀ fuel, legendreSum p n fuel ≤
      legendreSum p k fuel + legendreSum p (n - k) fuel +
      ((List.range fuel).filter (fun j => decide (p ^ (j + 1) ≤ n))).length := by
    intro fuel
    induction fuel with
    | zero => simp [legendreSum]
    | succ f ih =>
      rw [legendreSum, legendreSum, legendreSum, List.range_succ, List.filter_append, List.length_append]
      let d := p ^ (f + 1)
      have hd : 1 ≤ d := Nat.one_le_pow _ _ (by have := hp.1; omega)
      have hterm : n / d ≤ k / d + (n - k) / d + (if d ≤ n then 1 else 0) := by
        change n / d ≤ k / d + (n - k) / d + (if d ≤ n then 1 else 0)
        by_cases hdn : d ≤ n
        · simp only [hdn, ↓reduceIte]
          have h1 := Nat.div_add_mod k d
          have h2 := Nat.div_add_mod (n - k) d
          have h3 := Nat.div_add_mod n d
          have hm1 := Nat.mod_lt k (by omega : 0 < d)
          have hm2 := Nat.mod_lt (n - k) (by omega : 0 < d)
          have hmul : d * (n / d) < d * (k / d + (n - k) / d + 2) := by
            rw [Nat.mul_add, Nat.mul_add]; omega
          have hlt := Nat.lt_of_mul_lt_mul_left hmul
          omega
        · simp only [hdn, ↓reduceIte]
          have hlt : n < d := by omega
          rw [Nat.div_eq_of_lt hlt]
          exact Nat.zero_le _
      by_cases hdn : d ≤ n
      · simp [d, hdn] at hterm ⊢; omega
      · simp [d, hdn] at hterm ⊢; omega
  have hbound := hdiff_le n
  have hr_le_cnt : r ≤ ((List.range n).filter (fun j => decide (p ^ (j + 1) ≤ n))).length := by omega
  -- If `p^r > n`, then EVERY `j` with `p^(j+1) ≤ n` has `j + 1 < r` (so `j < r - 1`),
  -- hence `filter ⊆ List.range (r - 1)`, so `filter.length ≤ r - 1 < r`, contradiction!
  exact Classical.byContradiction fun hne => by
    have hr1 : 1 ≤ r := by cases r with | zero => simp at hne; omega | succ _ => omega
    have hsub : ∀ j, j ∈ (List.range n).filter (fun j => decide (p ^ (j + 1) ≤ n)) → j ∈ List.range (r - 1) := by
      intro j hj
      rw [List.mem_filter, decide_eq_true_eq] at hj
      rw [List.mem_range]
      exact Classical.byContradiction fun hne2 => by
        have hle : p ^ r ≤ p ^ (j + 1) := Nat.pow_le_pow_right (by have := hp.1; omega) (by omega)
        omega
    -- Any Nodup sublist of `List.range (r - 1)` has length `≤ r - 1`!
    have hpw_range : ∀ m, List.Pairwise (· < ·) (List.range m) := fun m => by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [List.range_succ, List.pairwise_append]
        refine ⟨ihm, by simp, fun x hx y hy => ?_⟩
        rw [List.mem_range] at hx; simp at hy; omega
    have hlen_sub : ∀ (l₁ l₂ : List Nat), l₁.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length := by
      intro l₁
      induction l₁ with
      | nil => intro _ _ _; simp
      | cons x xs ihx =>
        intro l₂ hnd hsub'
        rw [List.nodup_cons] at hnd
        have hx2 : x ∈ l₂ := hsub' x (by simp)
        have hperm : ∃ l₂', l₂.Perm (x :: l₂') := by
          have : ∀ l : List Nat, x ∈ l → ∃ l', l.Perm (x :: l') := by
            intro l; induction l with
            | nil => intro h; simp at h
            | cons y ys ihy =>
              intro h
              rw [List.mem_cons] at h
              rcases h with rfl | hy
              · exact ⟨ys, List.Perm.refl _⟩
              · rcases ihy hy with ⟨ys', hys'⟩
                exact ⟨y :: ys', List.Perm.trans (List.Perm.cons y hys') (List.Perm.swap x y ys')⟩
          exact this l₂ hx2
        rcases hperm with ⟨l₂', hl₂'⟩
        have hsub2 : ∀ y, y ∈ xs → y ∈ l₂' := by
          intro y hy
          have hy2 : y ∈ x :: l₂' := hl₂'.subset (hsub' y (by simp [hy]))
          rw [List.mem_cons] at hy2
          rcases hy2 with rfl | hy'
          · exact False.elim (hnd.1 hy)
          · exact hy'
        have hle2 := ihx l₂' hnd.2 hsub2
        have hlen_eq := hl₂'.length_eq
        simp at hlen_eq ⊢; omega
    have hle_r1 := hlen_sub _ (List.range (r - 1)) ((nodup_of_pairwise_lt (hpw_range n)).filter _) hsub
    rw [List.length_range] at hle_r1
    omega

/-- Decidable primality check (for defining `primorial` and `prodPrimesRange`). -/
def isPrimeB (p : Nat) : Bool :=
  decide (2 ≤ p) && (divisors p).length == 2

theorem isPrimeB_iff (p : Nat) : isPrimeB p = true ↔ IsPrime p := by
  unfold isPrimeB
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hp2, hlen⟩; exact isPrime_of_divisors_len_two hp2 hlen
  · intro hp
    refine ⟨hp.1, ?_⟩
    have hdiv : divisors p = [1, p] := by
      apply list_eq_of_strictly_sorted_iff (divisors_strictly_sorted p) (by simp; exact hp.1)
      intro d
      rw [mem_divisors_iff (by have := hp.1; omega)]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨_, hdp⟩; exact hp.2 d hdp
      · rintro (rfl | rfl)
        · exact ⟨by omega, Nat.one_dvd p⟩
        · exact ⟨by have := hp.1; omega, Nat.dvd_refl d⟩
    rw [hdiv]; rfl

/-- Product of all primes `p` with `lo ≤ p ≤ hi` (recursive on `hi`). -/
def prodPrimesLe (lo : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => (if lo ≤ n + 1 ∧ isPrimeB (n + 1) then n + 1 else 1) * prodPrimesLe lo n

theorem prodPrimesLe_pos (lo n : Nat) : 1 ≤ prodPrimesLe lo n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    unfold prodPrimesLe
    by_cases h : lo ≤ k + 1 ∧ isPrimeB (k + 1) = true
    · simp only [h, and_self, ↓reduceIte]; exact Nat.mul_pos (by omega : 0 < k + 1) ih
    · simp only [h, ↓reduceIte, Nat.one_mul]; exact ih

theorem prodPrimesLe_split (a b c : Nat) (hab : a ≤ b + 1) (hbc : b ≤ c) :
    prodPrimesLe a c = prodPrimesLe (b + 1) c * prodPrimesLe a b := by
  induction c with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; simp [prodPrimesLe]
  | succ c ih =>
    by_cases hbc_eq : b = c + 1
    · rw [hbc_eq]
      have h1 : prodPrimesLe (c + 1 + 1) (c + 1) = 1 := by
        have haux : ∀ m, m < c + 2 → prodPrimesLe (c + 2) m = 1 := fun m => by
          induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro hm; unfold prodPrimesLe
            have hf : ¬ (c + 2 ≤ m + 1 ∧ isPrimeB (m + 1) = true) := by omega
            simp only [hf, ↓reduceIte, Nat.one_mul]; exact ihm (by omega)
        exact haux (c + 1) (by omega)
      rw [h1, Nat.one_mul]
    · have hih := ih (by omega)
      conv => lhs; unfold prodPrimesLe
      conv => rhs; arg 1; unfold prodPrimesLe
      have hle1 : b + 1 ≤ c + 1 := by omega
      have hle2 : a ≤ c + 1 := by omega
      by_cases hp : isPrimeB (c + 1) = true
      · simp only [hle1, hle2, hp, and_self, ↓reduceIte, hih]; grind
      · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, and_false, ↓reduceIte, Nat.one_mul, hih]

theorem prodPrimesLe_dvd_of_all_dvd (lo hi m : Nat) (_hm : 1 ≤ m)
    (hall : ∀ p, IsPrime p → lo ≤ p → p ≤ hi → p ∣ m) :
    prodPrimesLe lo hi ∣ m := by
  -- Also prove `∀ q, IsPrime q → q ∣ prodPrimesLe lo hi → lo ≤ q ∧ q ≤ hi`!
  have hpr : ∀ n q, IsPrime q → q ∣ prodPrimesLe lo n → lo ≤ q ∧ q ≤ n := by
    intro n; induction n with
    | zero =>
      intro q hq h; have := Nat.le_of_dvd (by decide : 0 < 1) h; have := hq.1; omega
    | succ k ih =>
      intro q hq hdvd
      unfold prodPrimesLe at hdvd
      by_cases h : lo ≤ k + 1 ∧ isPrimeB (k + 1) = true
      · simp only [h, and_self, ↓reduceIte] at hdvd
        rcases dvd_of_prime_dvd_mul hq hdvd with h1 | h2
        · have hkpr := (isPrimeB_iff (k + 1)).mp h.2
          rcases hkpr.2 q h1 with h1' | rfl
          · have := hq.1; omega
          · exact ⟨h.1, Nat.le_refl _⟩
        · rcases ih q hq h2 with ⟨hlo, hle⟩; exact ⟨hlo, by omega⟩
      · simp only [h, ↓reduceIte, Nat.one_mul] at hdvd
        rcases ih q hq hdvd with ⟨hlo, hle⟩; exact ⟨hlo, by omega⟩
  induction hi with
  | zero => exact Nat.one_dvd m
  | succ k ih =>
    unfold prodPrimesLe
    by_cases h : lo ≤ k + 1 ∧ isPrimeB (k + 1) = true
    · simp only [h, and_self, ↓reduceIte]
      have hkpr := (isPrimeB_iff (k + 1)).mp h.2
      have hd1 : k + 1 ∣ m := hall (k + 1) hkpr h.1 (Nat.le_refl _)
      have hd2 : prodPrimesLe lo k ∣ m := ih (fun p hp h1 h2 => hall p hp h1 (by omega))
      have hcop : Nat.Coprime (k + 1) (prodPrimesLe lo k) := by
        unfold Nat.Coprime
        rcases hkpr.2 _ (Nat.gcd_dvd_left _ _) with h1 | hk'
        · exact h1
        · exfalso
          have := hpr k (k + 1) hkpr (hk' ▸ Nat.gcd_dvd_right _ _)
          omega
      exact hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
    · simp only [h, ↓reduceIte, Nat.one_mul]
      exact ih (fun p hp h1 h2 => hall p hp h1 (by omega))

/-- **Erdős's Primorial Bound**: `primorial n = prodPrimesLe 1 n ≤ 4 ^ n` for ALL `n : Nat`! -/
theorem primorial_le_four_pow (n : Nat) : prodPrimesLe 1 n ≤ 4 ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => decide
    | succ n' =>
      cases n' with
      | zero => decide
      | succ n'' =>
        cases n'' with
        | zero => decide
        | succ m =>
          -- `n = m + 3 ≥ 3`
          by_cases hev : (m + 3) % 2 = 0
          · -- Even `≥ 4`: NOT prime, so `prodPrimesLe 1 (m+3) = prodPrimesLe 1 (m+2) ≤ 4^(m+2) ≤ 4^(m+3)`!
            have hnp : ¬ isPrimeB (m + 3) = true := fun h => by
              have hpr := (isPrimeB_iff (m + 3)).mp h
              have h2d : 2 ∣ m + 3 := Nat.dvd_of_mod_eq_zero hev
              rcases hpr.2 2 h2d with h1 | h2 <;> omega
            have heq : prodPrimesLe 1 (m + 3) = prodPrimesLe 1 (m + 2) := by
              conv => lhs; unfold prodPrimesLe
              simp [hnp]
            rw [heq]
            exact Nat.le_trans (ih (m + 2) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
          · -- Odd `2 * k + 1` with `k = (m + 2) / 2 ≥ 1`:
            let k := (m + 2) / 2
            have hn_eq : m + 3 = 2 * k + 1 := by omega
            have hk1 : 1 ≤ k := by omega
            rw [hn_eq, prodPrimesLe_split 1 (k + 1) (2 * k + 1) (by omega) (by omega)]
            -- Every prime `p ∈ [k + 2, 2*k + 1]` divides `choose (2*k + 1) k`!
            have hall_dvd : ∀ p, IsPrime p → k + 2 ≤ p → p ≤ 2 * k + 1 → p ∣ choose (2 * k + 1) k := by
              intro p hp hp1 hp2
              have hcm := choose_mul_fact (2 * k + 1) k (by omega)
              have hp_fact : ∀ t, t < p → ¬ p ∣ fact t := fun t => by
                induction t with
                | zero => intro _ h; have := Nat.le_of_dvd (by decide : 0 < 1) h; have := hp.1; omega
                | succ t iht =>
                  intro hlt h
                  rcases dvd_of_prime_dvd_mul hp h with h1 | h2
                  · have := Nat.le_of_dvd (by omega) h1; omega
                  · exact iht (by omega) h2
              have hp_dvd_fact : ∀ t, p ≤ t → p ∣ fact t := fun t => by
                induction t with
                | zero => intro h; have := hp.1; omega
                | succ t iht =>
                  intro hle
                  by_cases heq : p = t + 1
                  · subst heq; exact Nat.dvd_mul_right (t + 1) (fact t)
                  · exact Nat.dvd_trans (iht (by omega)) (Nat.dvd_mul_left (fact t) (t + 1))
              have hp_top : p ∣ fact (2 * k + 1) := hp_dvd_fact (2 * k + 1) hp2
              have hcop_bot : Nat.Coprime p (fact k * fact (2 * k + 1 - k)) := by
                have hnot : ¬ p ∣ fact k * fact (2 * k + 1 - k) := fun h => by
                  rcases dvd_of_prime_dvd_mul hp h with h1 | h2
                  · exact hp_fact k (by omega) h1
                  · exact hp_fact (2 * k + 1 - k) (by omega) h2
                unfold Nat.Coprime
                rcases hp.2 _ (Nat.gcd_dvd_left p _) with h1 | hp'
                · exact h1
                · exact absurd (hp' ▸ Nat.gcd_dvd_right p _) hnot
              exact hcop_bot.dvd_of_dvd_mul_right (hcm.symm ▸ hp_top)
            have hchoose_pos : 1 ≤ choose (2 * k + 1) k := by
              have hcm := choose_mul_fact (2 * k + 1) k (by omega)
              have hfp := fact_pos (2 * k + 1)
              cases hcv : choose (2 * k + 1) k with
              | zero => rw [hcv, Nat.zero_mul] at hcm; omega
              | succ _ => omega
            have hdvd_mid := prodPrimesLe_dvd_of_all_dvd (k + 2) (2 * k + 1) (choose (2 * k + 1) k) hchoose_pos hall_dvd
            have hmid_le : prodPrimesLe (k + 2) (2 * k + 1) ≤ 4 ^ k :=
              Nat.le_trans (Nat.le_of_dvd hchoose_pos hdvd_mid) (choose_odd_upper k)
            have hlow_le : prodPrimesLe 1 (k + 1) ≤ 4 ^ (k + 1) := ih (k + 1) (by omega)
            calc prodPrimesLe (k + 2) (2 * k + 1) * prodPrimesLe 1 (k + 1)
              _ ≤ 4 ^ k * 4 ^ (k + 1) := Nat.mul_le_mul hmid_le hlow_le
              _ = 4 ^ (2 * k + 1) := by rw [← Nat.pow_add]; congr 1; omega

/-- Factoring upper bound: if `x ≥ 1` has all prime factors `≤ K` and every prime power `p^r ∣ x`
satisfies `p^r ≤ U`, and `U < (B + 1) * (B + 1)`, then `x ≤ U ^ B * prodPrimesLe 1 K`! -/
theorem smooth_factor_upper {U B : Nat} (hU : 1 ≤ U) (hB : U < (B + 1) * (B + 1)) :
    ∀ K x, 1 ≤ x →
      (∀ p, IsPrime p → p ∣ x → p ≤ K) →
      (∀ p r, IsPrime p → p ^ r ∣ x → p ^ r ≤ U) →
      x ≤ U ^ (min K B) * prodPrimesLe (B + 1) K := by
  intro K
  induction K with
  | zero =>
    intro x hx hall _
    have hx1 : x = 1 := by
      by_cases hx2 : 2 ≤ x
      · rcases exists_prime_dvd hx2 with ⟨p, hp, hpx⟩
        have := hall p hp hpx; have := hp.1; omega
      · omega
    subst hx1; simp [prodPrimesLe]
  | succ K ih =>
    intro x hx hall hpow
    by_cases hpr : IsPrime (K + 1)
    · rcases extract_prime_power hx hpr with ⟨r, y, hxy, hpy, hy1⟩
      have hall_y : ∀ p, IsPrime p → p ∣ y → p ≤ K := by
        intro p hp hpy'
        have hpx : p ∣ x := Nat.dvd_trans hpy' ⟨(K + 1) ^ r, by rw [hxy, Nat.mul_comm]⟩
        have hle := hall p hp hpx
        by_cases heq : p = K + 1
        · subst heq; exact absurd hpy' hpy
        · omega
      have hpow_y : ∀ p s, IsPrime p → p ^ s ∣ y → p ^ s ≤ U := fun p s hp hs =>
        hpow p s hp (Nat.dvd_trans hs ⟨(K + 1) ^ r, by rw [hxy, Nat.mul_comm]⟩)
      have hy_le := ih y hy1 hall_y hpow_y
      have hprB : isPrimeB (K + 1) = true := (isPrimeB_iff (K + 1)).mpr hpr
      by_cases hKB : K + 1 ≤ B
      · have hmin : min (K + 1) B = min K B + 1 := by omega
        have hpr_le : (K + 1) ^ r ≤ U := hpow (K + 1) r hpr ⟨y, hxy⟩
        have hprod_eq : prodPrimesLe (B + 1) (K + 1) = prodPrimesLe (B + 1) K := by
          conv => lhs; unfold prodPrimesLe
          have hf : ¬ (B + 1 ≤ K + 1 ∧ isPrimeB (K + 1) = true) := by omega
          simp only [hf, ↓reduceIte, Nat.one_mul]
        rw [hxy, hmin, Nat.pow_succ', hprod_eq]
        calc (K + 1) ^ r * y
          _ ≤ U * (U ^ min K B * prodPrimesLe (B + 1) K) := Nat.mul_le_mul hpr_le hy_le
          _ = U * U ^ min K B * prodPrimesLe (B + 1) K := by rw [Nat.mul_assoc]
      · have hmin : min (K + 1) B = min K B := by omega
        have hr_le1 : r ≤ 1 := by
          exact Classical.byContradiction fun hne => by
            have h2 : (K + 1) ^ 2 ∣ x :=
              Nat.dvd_trans ⟨(K + 1) ^ (r - 2), by rw [← Nat.pow_add]; congr 1; omega⟩ ⟨y, hxy⟩
            have hle2 := hpow (K + 1) 2 hpr h2
            have hsq : (B + 1) * (B + 1) ≤ (K + 1) ^ 2 := by
              rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
            omega
        have hpr_le : (K + 1) ^ r ≤ K + 1 := by
          cases r with
          | zero => simp
          | succ s =>
            have hs0 : s = 0 := by omega
            subst hs0; simp
        have hprod_eq : prodPrimesLe (B + 1) (K + 1) = (K + 1) * prodPrimesLe (B + 1) K := by
          conv => lhs; unfold prodPrimesLe
          have hcond : B + 1 ≤ K + 1 ∧ isPrimeB (K + 1) = true := ⟨by omega, hprB⟩
          simp [hcond]
        rw [hxy, hmin, hprod_eq]
        calc (K + 1) ^ r * y
          _ ≤ (K + 1) * (U ^ min K B * prodPrimesLe (B + 1) K) := Nat.mul_le_mul hpr_le hy_le
          _ = U ^ min K B * ((K + 1) * prodPrimesLe (B + 1) K) := by grind
    · have hall' : ∀ p, IsPrime p → p ∣ x → p ≤ K := by
        intro p hp hpx
        have hle := hall p hp hpx
        by_cases heq : p = K + 1
        · subst heq; exact absurd hp hpr
        · omega
      have hih := ih x hx hall' hpow
      have hnpB : ¬ isPrimeB (K + 1) = true := fun h => hpr ((isPrimeB_iff (K + 1)).mp h)
      have hprod_eq : prodPrimesLe (B + 1) (K + 1) = prodPrimesLe (B + 1) K := by
        conv => lhs; unfold prodPrimesLe
        simp [hnpB]
      rw [hprod_eq]
      exact Nat.le_trans hih (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hU (by omega)))

/-- Pure `Nat` arithmetic lemma: `t^4 < 2^t` for all `t ≥ 17`! -/
theorem pow4_lt_two_pow (t : Nat) (ht : 17 ≤ t) : t ^ 4 < 2 ^ t := by
  induction t with
  | zero => omega
  | succ k ih =>
    by_cases hk17 : k = 16
    · subst hk17; decide
    · have hk : 17 ≤ k := by omega
      have hprev := ih hk
      -- Show `(k + 1)^4 < 2 * k^4` for `k ≥ 17`!
      have hstep : (k + 1) ^ 4 < 2 * k ^ 4 := by
        have h1 : (k + 1) ^ 4 = k ^ 4 + 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 := by
          simp only [Nat.pow_succ, Nat.pow_zero]; grind
        have h2 : 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 < k ^ 4 := by
          have hk2 : 17 * k ≤ k ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right k hk
          have hk3 : 17 * k ^ 2 ≤ k ^ 3 := by
            have : k ^ 3 = k * k ^ 2 := Nat.pow_succ'
            rw [this]; exact Nat.mul_le_mul_right (k ^ 2) hk
          have hk4 : 17 * k ^ 3 ≤ k ^ 4 := by
            have : k ^ 4 = k * k ^ 3 := Nat.pow_succ'
            rw [this]; exact Nat.mul_le_mul_right (k ^ 3) hk
          omega
        omega
      calc (k + 1) ^ 4
        _ < 2 * k ^ 4 := hstep
        _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left hprev (by omega)
        _ = 2 ^ (k + 1) := by rw [Nat.pow_succ']

/-- **Factor-of-4 Prime Existence Theorem**:
For EVERY `A ≥ 3`, there exists a prime `q` with `4 * A ≤ q` and `q < 16 * A`! -/
theorem exists_prime_in_quad_interval (A : Nat) (hA : 3 ≤ A) :
    ∃ q : Nat, IsPrime q ∧ 4 * A ≤ q ∧ q < 16 * A := by
  by_cases h1 : A ≤ 3
  · exact ⟨13, isPrime_13, by omega, by omega⟩
  · by_cases h2 : A ≤ 11
    · exact ⟨47, isPrime_47, by omega, by omega⟩
    · by_cases h3 : A ≤ 44
      · exact ⟨179, isPrime_179, by omega, by omega⟩
      · by_cases h4 : A ≤ 175
        · exact ⟨701, isPrime_701, by omega, by omega⟩
        · -- `A ≥ 176`, so `M = 8 * A ≥ 1408`!
          let M := 8 * A
          have hM : 1408 ≤ M := by omega
          exact Classical.byContradiction fun hno => by
            -- Suppose NO prime lies in `[4 * A, 16 * A)` = `[M / 2, 2 * M)`.
            -- Since `2 * M = 16 * A` and `M / 2 = 4 * A` are both even `≥ 704`,
            -- EVERY prime `p ∣ choose (2 * M) M` satisfies `p ≤ M / 2 = 4 * A`!
            have hall_p : ∀ p, IsPrime p → p ∣ choose (2 * M) M → p ≤ 4 * A := by
              intro p hp hpdvd
              have hp_le_2M : p ≤ 2 * M := by
                have h1 := prime_pow_dvd_choose_le (n := 2 * M) (k := M) (r := 1) hp (by omega) (by omega) (by simpa using hpdvd)
                simpa using h1
              have hp_lt_2M : p < 2 * M := by
                exact Classical.byContradiction fun hne => by
                  have hpeq : p = 2 * M := by omega
                  have h2p : 2 ∣ p := ⟨M, hpeq⟩
                  rcases hp.2 2 h2p with h1 | h2 <;> omega
              exact Classical.byContradiction fun hne => hno ⟨p, hp, by omega, by omega⟩
            -- Pick `B` with `B^2 ≤ 2 * M < (B + 1)^2` via `exists_least`:
            have hexB : ∃ b, 2 * M < (b + 1) * (b + 1) := ⟨2 * M, by
              have : 2 * M * 1 < (2 * M + 1) * (2 * M + 1) := by
                have h1 : 2 * M < 2 * M + 1 := by omega
                have h2 : 1 ≤ 2 * M + 1 := by omega
                calc 2 * M * 1 < (2 * M + 1) * 1 := Nat.mul_lt_mul_of_pos_right h1 (by omega)
                  _ ≤ (2 * M + 1) * (2 * M + 1) := Nat.mul_le_mul_left _ h2
              omega⟩
            rcases exists_least (fun b => 2 * M < (b + 1) * (b + 1)) hexB with ⟨B, hB_gt, hB_min⟩
            have hB1 : 1 ≤ B := by
              cases B with | zero => simp at hB_gt; omega | succ _ => omega
            have hB_sq : B * B ≤ 2 * M := by
              have := hB_min (B - 1) (by omega)
              have hsub : B - 1 + 1 = B := by omega
              rw [hsub] at this; omega
            have hchoose_pos : 1 ≤ choose (2 * M) M := by
              have hlow := choose_central_lower M
              have h4p : 1 ≤ 4 ^ M := Nat.one_le_pow _ _ (by omega)
              cases hcv : choose (2 * M) M with
              | zero => rw [hcv, Nat.mul_zero] at hlow; omega
              | succ _ => omega
            have hupper := smooth_factor_upper (U := 2 * M) (B := B) (by omega) hB_gt (4 * A)
              (choose (2 * M) M) hchoose_pos hall_p (fun p r hp hd => prime_pow_dvd_choose_le hp (by omega) (by omega) hd)
            have hprod_le_prim : prodPrimesLe (B + 1) (4 * A) ≤ prodPrimesLe 1 (4 * A) := by
              by_cases hBA : B ≤ 4 * A
              · rw [prodPrimesLe_split 1 B (4 * A) (by omega) hBA]
                have h1 := prodPrimesLe_pos 1 B
                simpa using Nat.mul_le_mul_left (prodPrimesLe (B + 1) (4 * A)) h1
              · have heq1 : prodPrimesLe (B + 1) (4 * A) = 1 := by
                  have haux : ∀ m, m < B + 1 → prodPrimesLe (B + 1) m = 1 := fun m => by
                    induction m with
                    | zero => intro _; rfl
                    | succ m ihm =>
                      intro hm; unfold prodPrimesLe
                      have hf : ¬ (B + 1 ≤ m + 1 ∧ isPrimeB (m + 1) = true) := by omega
                      simp only [hf, ↓reduceIte, Nat.one_mul]; exact ihm (by omega)
                  exact haux (4 * A) (by omega)
                rw [heq1]; exact prodPrimesLe_pos 1 (4 * A)
            have hprim_le : prodPrimesLe 1 (4 * A) ≤ 2 ^ M := by
              calc prodPrimesLe 1 (4 * A)
                _ ≤ 4 ^ (4 * A) := primorial_le_four_pow (4 * A)
                _ = 2 ^ M := by rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_mul]; congr 1; omega
            have hchoose_le : choose (2 * M) M ≤ (2 * M) ^ B * 2 ^ M := by
              calc choose (2 * M) M
                _ ≤ (2 * M) ^ min (4 * A) B * prodPrimesLe (B + 1) (4 * A) := hupper
                _ ≤ (2 * M) ^ B * 2 ^ M :=
                  Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
                    (Nat.le_trans hprod_le_prim hprim_le)
            -- Now prove `(2 * M + 1) * (2 * M) ^ B < 2 ^ M` using `t = M / (B + 1) ≥ 26` and `t^4 < 2^t`!
            have h26 : 26 * (B + 1) ≤ M := by
              exact Classical.byContradiction fun hne => by
                have h1 : M - 25 ≤ 26 * B := by omega
                have h2 : (M - 25) * (M - 25) ≤ (26 * B) * (26 * B) := Nat.mul_le_mul h1 h1
                have h3 : (26 * B) * (26 * B) = 676 * (B * B) := by grind
                have h4 : 676 * (B * B) ≤ 676 * (2 * M) := Nat.mul_le_mul_left 676 hB_sq
                have h5 : (M - 25) * (M - 25) + 50 * M = M * M + 625 := by
                  have : M = (M - 25) + 25 := by omega
                  conv => rhs; rw [this]
                  grind
                have h6 : 1408 * M ≤ M * M := Nat.mul_le_mul_right M hM
                omega
            let t := M / (B + 1)
            have ht26 : 26 ≤ t := by
              have := Nat.div_le_div_right (c := B + 1) h26
              rwa [Nat.mul_div_cancel _ (by omega)] at this
            have ht_mul_le : t * (B + 1) ≤ M := by
              change (M / (B + 1)) * (B + 1) ≤ M
              have := Nat.div_add_mod M (B + 1); rw [Nat.mul_comm] at this; omega
            have hM_lt : M < 2 * t * (B + 1) := by
              have hdiv := Nat.div_add_mod M (B + 1)
              have hmod := Nat.mod_lt M (by omega : 0 < B + 1)
              have h1 : M < (t + 1) * (B + 1) := by
                change M < (M / (B + 1) + 1) * (B + 1)
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (M / (B + 1))]; omega
              have h2 : (t + 1) * (B + 1) ≤ (2 * t) * (B + 1) := Nat.mul_le_mul_right (B + 1) (by omega)
              omega
            have hB1_sq : (B + 1) * (B + 1) ≤ 8 * M := by
              have h1 : B + 1 ≤ 2 * B := by omega
              have h2 : (B + 1) * (B + 1) ≤ (2 * B) * (2 * B) := Nat.mul_le_mul h1 h1
              have h3 : (2 * B) * (2 * B) = 4 * (B * B) := by grind
              have h4 : 4 * (B * B) ≤ 4 * (2 * M) := Nat.mul_le_mul_left 4 hB_sq
              omega
            have hM_lt_t2 : M < 32 * (t * t) := by
              have hsq : M * M < (2 * t * (B + 1)) * (2 * t * (B + 1)) := Nat.mul_lt_mul'' hM_lt hM_lt
              have hre : (2 * t * (B + 1)) * (2 * t * (B + 1)) = 4 * (t * t) * ((B + 1) * (B + 1)) := by grind
              have hle : 4 * (t * t) * ((B + 1) * (B + 1)) ≤ 4 * (t * t) * (8 * M) :=
                Nat.mul_le_mul_left _ hB1_sq
              have hlt : M * M < (32 * (t * t)) * M := by
                have : 4 * (t * t) * (8 * M) = (32 * (t * t)) * M := by grind
                omega
              exact Nat.lt_of_mul_lt_mul_right hlt
            have h2M1_lt_t4 : 2 * M + 1 < t ^ 4 := by
              have ht2_ge : 676 ≤ t * t := Nat.mul_le_mul ht26 ht26
              have ht4_eq : t ^ 4 = (t * t) * (t * t) := by simp only [Nat.pow_succ, Nat.pow_zero]; grind
              have hge : 676 * (t * t) ≤ (t * t) * (t * t) := Nat.mul_le_mul_right (t * t) ht2_ge
              omega
            have h2M1_lt_2t : 2 * M + 1 < 2 ^ t := Nat.lt_trans h2M1_lt_t4 (pow4_lt_two_pow t (by omega))
            have hpow_strict : (2 * M + 1) ^ (B + 1) < (2 ^ t) ^ (B + 1) := by
              have haux : ∀ k, 1 ≤ k → (2 * M + 1) ^ k < (2 ^ t) ^ k := fun k hk => by
                induction k with
                | zero => omega
                | succ s ihs =>
                  cases s with
                  | zero => simpa using h2M1_lt_2t
                  | succ s' =>
                    have hprev := ihs (by omega)
                    rw [Nat.pow_succ, Nat.pow_succ]
                    calc (2 * M + 1) ^ (s' + 1) * (2 * M + 1)
                      _ < (2 ^ t) ^ (s' + 1) * (2 * M + 1) := Nat.mul_lt_mul_of_pos_right hprev (by omega)
                      _ < (2 ^ t) ^ (s' + 1) * 2 ^ t := Nat.mul_lt_mul_of_pos_left h2M1_lt_2t (Nat.pow_pos (Nat.pow_pos (by omega)))
              exact haux (B + 1) (by omega)
            have hsmall_lt : (2 * M + 1) * (2 * M) ^ B < 2 ^ M := by
              calc (2 * M + 1) * (2 * M) ^ B
                _ ≤ (2 * M + 1) * (2 * M + 1) ^ B :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) B)
                _ = (2 * M + 1) ^ (B + 1) := by rw [Nat.pow_succ']
                _ < (2 ^ t) ^ (B + 1) := hpow_strict
                _ = 2 ^ (t * (B + 1)) := by rw [← Nat.pow_mul]
                _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) ht_mul_le
            -- Combine with `4^M = 2^M * 2^M ≤ (2*M + 1) * choose (2*M) M ≤ (2*M + 1) * (2*M)^B * 2^M < 2^M * 2^M`:
            have hlow := choose_central_lower M
            have h4eq : 4 ^ M = 2 ^ M * 2 ^ M := by
              rw [show 4 = 2 * 2 from rfl, Nat.mul_pow]
            have hcomb : 2 ^ M * 2 ^ M ≤ ((2 * M + 1) * (2 * M) ^ B) * 2 ^ M := by
              calc 2 ^ M * 2 ^ M
                _ = 4 ^ M := h4eq.symm
                _ ≤ (2 * M + 1) * choose (2 * M) M := hlow
                _ ≤ (2 * M + 1) * ((2 * M) ^ B * 2 ^ M) := Nat.mul_le_mul_left _ hchoose_le
                _ = ((2 * M + 1) * (2 * M) ^ B) * 2 ^ M := by rw [Nat.mul_assoc]
            have hlt_both : ((2 * M + 1) * (2 * M) ^ B) * 2 ^ M < 2 ^ M * 2 ^ M :=
              Nat.mul_lt_mul_of_pos_right hsmall_lt (Nat.pow_pos (by omega))
            omega

/-- **Conjecture 4 Upper Construction**:
For EVERY `h ≥ 2` and `A = A038547(h)`, there exists an odd `M` (`M = A * q`) such that
`oddDivCount (2 * M) = 2 * h`, `srsParts (2 * M) = 2`, and `2 * M < 32 * A^2`! -/
theorem conj4_upper_construction {h A : Nat} (hh : 2 ≤ h) (hA : IsMinOddWithDivCount h A) :
    ∃ M : Nat, 1 ≤ M ∧ M % 2 = 1 ∧ oddDivCount (2 * M) = 2 * h ∧ srsParts (2 * M) = 2 ∧
      2 * M < 32 * (A * A) := by
  have hA3 : 3 ≤ A := by
    have hA1 := hA.1
    have hAodd := hA.2.1
    by_cases h1 : A = 1
    · have := hA.2.2.1; rw [h1] at this; simp [divisors] at this; omega
    · omega
  rcases exists_prime_in_quad_interval A hA3 with ⟨q, hq, h4Aq, hq16A⟩
  have hq_odd : q % 2 = 1 := by
    exact Classical.byContradiction fun hne => by
      have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hq.2 2 h2q with h1 | h2 <;> omega
  have hAq_odd : (A * q) % 2 = 1 := by
    rw [Nat.mul_mod, hA.2.1, hq_odd]
  have hAq1 : 1 ≤ A * q := Nat.mul_pos (by omega) (by omega)
  have hcop_Aq : Nat.Coprime A q := by
    unfold Nat.Coprime
    rcases hq.2 _ (Nat.gcd_dvd_right A q) with h1 | hq'
    · exact h1
    · exfalso
      have hqA : q ∣ A := hq' ▸ Nat.gcd_dvd_left A q
      have := Nat.le_of_dvd (by omega) hqA; omega
  have hoddDiv : oddDivCount (2 * (A * q)) = 2 * h := by
    unfold oddDivCount
    rw [oddPart_two_mul_of_odd hAq1 hAq_odd, divisors_coprime_length (by omega) (by omega) hcop_Aq,
        hA.2.2.1]
    have hqlen : (divisors q).length = 2 := by
      have h1 := (isPrimeB_iff q).mpr hq
      unfold isPrimeB at h1; simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1.2
    rw [hqlen, Nat.mul_comm]
  -- Show `divisors (A * q) = divisors A ++ (divisors A).map (· * q)`!
  have hdiv_eq : divisors (A * q) = divisors A ++ (divisors A).map (· * q) := by
    apply list_eq_of_strictly_sorted_iff (divisors_strictly_sorted (A * q))
    · rw [List.pairwise_append]
      refine ⟨divisors_strictly_sorted A, ?_, ?_⟩
      · rw [List.pairwise_map]
        exact (divisors_strictly_sorted A).imp (fun {x y} hxy => Nat.mul_lt_mul_of_pos_right hxy (by omega))
      · intro x hx y hy
        have hxA : x ≤ A := Nat.le_of_dvd (by omega) ((mem_divisors_iff (by omega)).mp hx).2
        rw [List.mem_map] at hy; rcases hy with ⟨z, hz, rfl⟩
        have hz1 : 1 ≤ z := ((mem_divisors_iff (by omega)).mp hz).1
        have hqz : q ≤ z * q := by simpa using Nat.mul_le_mul_right q hz1
        omega
    · intro d
      rw [mem_divisors_iff hAq1, List.mem_append, List.mem_map]
      constructor
      · rintro ⟨hd1, hd⟩
        by_cases hqd : q ∣ d
        · rcases hqd with ⟨z, rfl⟩
          have hz1 : 1 ≤ z := by cases z with | zero => simp at hd1 | succ _ => omega
          have hzA : z ∣ A := by
            rw [Nat.mul_comm A q] at hd
            exact Nat.dvd_of_mul_dvd_mul_left (by omega) hd
          exact Or.inr ⟨z, (mem_divisors_iff (by omega)).mpr ⟨hz1, hzA⟩, Nat.mul_comm z q⟩
        · have hcop_dq : Nat.Coprime d q := by
            unfold Nat.Coprime
            rcases hq.2 _ (Nat.gcd_dvd_right d q) with h1 | hq'
            · exact h1
            · exact absurd (hq' ▸ Nat.gcd_dvd_left d q) hqd
          exact Or.inl ((mem_divisors_iff (by omega)).mpr ⟨hd1, hcop_dq.dvd_of_dvd_mul_right hd⟩)
      · rintro (hdA | ⟨z, hzA, rfl⟩)
        · have h1 := (mem_divisors_iff (by omega)).mp hdA
          exact ⟨h1.1, Nat.dvd_trans h1.2 (Nat.dvd_mul_right A q)⟩
        · have h1 := (mem_divisors_iff (by omega)).mp hzA
          exact ⟨Nat.mul_pos h1.1 (by omega), Nat.mul_dvd_mul_right h1.2 q⟩
  -- Compute `srsParts (2 * (A * q)) = 2` via `srs_miracle_formula` + `conj2_A384704_full`!
  have hsrsA : countShiftGaps 4 (divisors A) = 0 := by
    have h2A := (conj2_A384704_full h A hh hA).2.2.1
    have hmir := srs_miracle_formula 1 A hA.2.1 (by omega)
    simp only [Nat.pow_one] at hmir
    rw [h2A] at hmir
    change 1 = 1 + countShiftGaps 4 (divisors A) at hmir
    omega
  have hscale : ∀ l : List Nat, countShiftGaps 4 (l.map (· * q)) = countShiftGaps 4 l := by
    intro l; induction l with
    | nil => rfl
    | cons u us ihu =>
      cases us with
      | nil => rfl
      | cons v vs =>
        simp only [List.map_cons] at ihu
        simp only [List.map_cons, countShiftGaps]
        have hiff : 4 * (u * q) ≤ v * q ↔ 4 * u ≤ v := by
          constructor
          · intro h
            have : (4 * u) * q ≤ v * q := by grind
            exact Nat.le_of_mul_le_mul_right this (by omega)
          · intro h
            have : (4 * u) * q ≤ v * q := Nat.mul_le_mul_right q h
            grind
        by_cases hc : 4 * u ≤ v
        · simp only [hc, hiff.mpr hc, ↓reduceIte, ihu]
        · have hnc : ¬ 4 * (u * q) ≤ v * q := fun h => hc (hiff.mp h)
          simp only [hc, hnc, ↓reduceIte, ihu]
  have happ_bridge : ∀ (xs ys : List Nat) (a b : Nat),
      countShiftGaps 4 ((xs ++ [a]) ++ (b :: ys)) =
        countShiftGaps 4 (xs ++ [a]) + (if 4 * a ≤ b then 1 else 0) + countShiftGaps 4 (b :: ys) := by
    intro xs ys a b
    induction xs with
    | nil => simp [countShiftGaps]
    | cons u us ihu =>
      cases us with
      | nil => simp [countShiftGaps]; omega
      | cons v vs =>
        simp only [List.cons_append, countShiftGaps]
        have := ihu; simp only [List.cons_append] at this; omega
  -- `divisors A` ends with `A` and starts with `1`:
  have hA_head : ∃ tail, divisors A = 1 :: tail := by
    have h1m : 1 ∈ divisors A := (mem_divisors_iff (by omega)).mpr ⟨by omega, Nat.one_dvd A⟩
    have hsort := divisors_strictly_sorted A
    cases hd : divisors A with
    | nil => rw [hd] at h1m; simp at h1m
    | cons x xs =>
      rw [hd] at h1m hsort
      rw [List.pairwise_cons] at hsort
      have hx1 : 1 ≤ x := ((mem_divisors_iff (by omega)).mp (show x ∈ divisors A by rw [hd]; simp)).1
      rw [List.mem_cons] at h1m
      rcases h1m with rfl | h1'
      · exact ⟨xs, rfl⟩
      · have := hsort.1 1 h1'; omega
  have hA_last : ∃ pre, divisors A = pre ++ [A] := by
    have hAm : A ∈ divisors A := (mem_divisors_iff (by omega)).mpr ⟨by omega, Nat.dvd_refl A⟩
    have hsort := divisors_strictly_sorted A
    have hne : divisors A ≠ [] := fun h => by rw [h] at hAm; simp at hAm
    have hsplit_last : ∀ l : List Nat, l ≠ [] → ∃ pre x, l = pre ++ [x] := fun l => by
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons u us ihu =>
        intro _
        cases us with
        | nil => exact ⟨[], u, rfl⟩
        | cons v vs =>
          rcases ihu (by simp) with ⟨pre, x, hpre⟩
          exact ⟨u :: pre, x, by simp [hpre]⟩
    rcases hsplit_last (divisors A) hne with ⟨pre, x, hpre⟩
    have hx_eq : x = A := by
      have hx_mem : x ∈ divisors A := by rw [hpre]; simp
      have hx_le : x ≤ A := Nat.le_of_dvd (by omega) ((mem_divisors_iff (by omega)).mp hx_mem).2
      rw [hpre] at hAm hsort
      rw [List.mem_append, List.mem_singleton] at hAm
      rcases hAm with hA_pre | rfl
      · rw [List.pairwise_append] at hsort
        have := hsort.2.2 A hA_pre x (by simp)
        omega
      · rfl
    subst hx_eq
    exact ⟨pre, hpre⟩
  rcases hA_head with ⟨tail, htail⟩
  rcases hA_last with ⟨pre, hpre⟩
  have hsrs_2Aq : srsParts (2 * (A * q)) = 2 := by
    have heq1 : 2 * (A * q) = 2 ^ 1 * (A * q) := by simp
    rw [heq1, srs_miracle_formula 1 (A * q) hAq_odd hAq1]
    change 1 + countShiftGaps 4 (divisors (A * q)) = 2
    rw [hdiv_eq]
    have hmap_head : (divisors A).map (· * q) = q :: tail.map (· * q) := by
      rw [htail, List.map_cons, Nat.one_mul]
    conv => lhs; arg 2; arg 2; arg 1; rw [hpre]
    conv => lhs; arg 2; arg 2; arg 2; rw [hmap_head]
    rw [happ_bridge, ← hpre, ← hmap_head, hscale, hsrsA]
    simp [h4Aq]
  have hlt32 : 2 * (A * q) < 32 * (A * A) := by
    have h1 : A * q < A * (16 * A) := Nat.mul_lt_mul_of_pos_left hq16A (by omega)
    have h2 : 2 * (A * (16 * A)) = 32 * (A * A) := by grind
    omega
  exact ⟨A * q, hAq1, hAq_odd, hoddDiv, hsrs_2Aq, hlt32⟩

/-- **FULL PROOF OF OEIS A384704 CONJECTURE 4**:
For EVERY even `i > 2` (i.e. `i = 2 * h` with `h ≥ 2`), `T(i, 2) / 2` is ALWAYS ODD
(equivalently, `v2 (T(i, 2)) = 1`)! -/
theorem conj4_A384704_full (i k : Nat) (hi : 2 < i) (heven : i % 2 = 0) (hk : IsMinT i 2 k) :
    (k / 2) % 2 = 1 := by
  let h := i / 2
  have hh2 : 2 ≤ h := by omega
  have hi_eq : i = 2 * h := by omega
  rcases exists_minOddWithDivCount h (by omega) with ⟨A, hA⟩
  rcases conj4_upper_construction hh2 hA with ⟨M, hM1, _, hMdiv, hMsrs, hMlt⟩
  have hk_le : k ≤ 2 * M := hk.2.2.2 (2 * M) (by omega) (by rw [hi_eq]; exact hMdiv) hMsrs
  rcases oddPart_spec k hk.1 with ⟨heq, hodd_m⟩
  -- Rule out `v2 k = 0` (since `srs_odd_ge_three_of_tau_ge_four` gives `srsParts k ≥ 3`!):
  have hv2_ne0 : v2 k ≠ 0 := by
    intro hv0
    rw [hv0, Nat.pow_zero, Nat.one_mul] at heq
    have hm1 : 1 ≤ oddPart k := by omega
    have htau : 4 ≤ (divisors (oddPart k)).length := by
      have : oddDivCount k = i := hk.2.1
      unfold oddDivCount at this; omega
    have hge3 := srs_odd_ge_three_of_tau_ge_four hm1 hodd_m htau
    rw [heq] at hge3
    have := hk.2.2.1; omega
  -- Rule out `v2 k ≥ 2` (since `conj4_lower_bound_of_v2_ge_two` gives `32 * A^2 ≤ k ≤ 2 * M < 32 * A^2`!):
  have hv2_lt2 : v2 k < 2 := by
    exact Classical.byContradiction fun hne => by
      have hge := conj4_lower_bound_of_v2_ge_two hk.1 hh2 (by rw [← hi_eq]; exact hk.2.1)
        hk.2.2.1 (by omega) hA
      omega
  have hv2_eq1 : v2 k = 1 := by omega
  rw [hv2_eq1, Nat.pow_one] at heq
  rw [← heq, Nat.mul_div_cancel_left (oddPart k) (by omega : 0 < 2)]
  exact hodd_m

#print axioms srs_miracle_formula
#print axioms srs_odd_of_odd_div_count
#print axioms splitting_lemma
#print axioms exists_prime_in_quad_interval
#print axioms conj2_A384704_full
#print axioms conj2_A384704_half_odd
#print axioms conj3_A384704_full
#print axioms conj4_A384704_full
#print axioms conj5_A384704_full
#print axioms conj6_A384704_sharp
#print axioms conj6_A384704_exact_oeis

end SRSTriangle
