import Std

set_option maxHeartbeats 2000000

namespace Superdivisor

/-!
# OEIS A254748 — Numbers Without Superdivisors

Definition (OEIS A254748 / A247477):
For `n ≥ 1`, a positive divisor `k ∣ n` (with `d = n / k`) is a *superdivisor* of `n` if
`d + n` divides all three of:
  1. `d ^ d + n`
  2. `d ^ n + d`
  3. `n ^ d + d`
A number `n` is a *zerosuperdivisor number* (`n ∈ A254748`) if it has no superdivisor.

We prove three complete theorems in Lean 4.36.0 (zero `sorry`, standard axioms only):
1. **`prime_succ_no_superdivisor`** (**FULL PROOF + STRICT GENERALIZATION of OEIS A254748 Conjecture 2**):
   For EVERY odd prime `p`, `n = p + 1` has no superdivisor.
   Corollary **`twin_prime_avg_no_superdivisor`**: Every average `p + 1` of a twin prime pair
   `(p, p + 2)` (OEIS A014574) has no superdivisor.
2. **`even_perfect_no_superdivisor`** (**Even half of OEIS A254748 Conjecture 1**):
   For every `q ≥ 2` such that `2^q - 1` is prime (i.e. every even perfect number
   `n = 2^(q - 1) * (2^q - 1)` by Euclid–Euler), `n` has no superdivisor.
3. **`odd_has_superdivisor`**:
   Every odd `n ≥ 1` has `k = 1` as a superdivisor.
   Combined with Theorem 2, OEIS A254748 Conjecture 1 ("every perfect number has no superdivisor")
   is equivalent to the non-existence of odd perfect numbers.
-/

/-- Elementary primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- `k` is a superdivisor of `n` (matching OEIS A254748 / A247477 verbatim). -/
def IsSuperdivisor (n k : Nat) : Prop :=
  1 ≤ k ∧ k ∣ n ∧
  let d := n / k
  (d + n) ∣ (d ^ d + n) ∧
  (d + n) ∣ (d ^ n + d) ∧
  (d + n) ∣ (n ^ d + d)

/-- `n` has no superdivisors (`n ∈ A254748`). -/
def IsZeroSuperdivisor (n : Nat) : Prop :=
  ∀ k : Nat, ¬ IsSuperdivisor n k

/-! ### Part 1: Elementary Number Theory Helpers (Bezout, Euclid's Lemma, Fermat) -/

theorem strong_ind {P : Nat → Prop} (step : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  have h : ∀ N m, m ≤ N → P m := by
    intro N
    induction N with
    | zero =>
      intro m hm
      have : m = 0 := by omega
      subst this
      exact step 0 (fun _ hlt => by omega)
    | succ N ih =>
      intro m hm
      by_cases hle : m ≤ N
      · exact ih m hle
      · have : m = N + 1 := by omega
        subst this
        exact step (N + 1) (fun k hlt => ih k (by omega))
  exact fun n => h n n (Nat.le_refl n)

theorem cast_add (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := by omega

theorem cast_mul (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, cast_add, ih, cast_add]
    grind

theorem cast_pow (a k : Nat) : ((a ^ k : Nat) : Int) = (a : Int) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ, Int.pow_succ, cast_mul, ih]

theorem nat_pow_pred_mul (a n : Nat) (hn : 1 ≤ n) : a ^ n = a ^ (n - 1) * a := by
  cases n with
  | zero => omega
  | succ m => simp [Nat.pow_succ]

theorem bezout (a b : Nat) :
    ∃ x y : Int, (Nat.gcd a b : Int) = (a : Int) * x + (b : Int) * y := by
  revert a
  refine strong_ind (P := fun b => ∀ a, ∃ x y : Int, (Nat.gcd a b : Int) = (a : Int) * x + (b : Int) * y) ?_ b
  intro b ih a
  cases b with
  | zero =>
    refine ⟨1, 0, ?_⟩
    simp
  | succ b' =>
    let b := b' + 1
    have hlt : a % b < b := Nat.mod_lt a (by omega)
    rcases ih (a % b) hlt b with ⟨x, y, hxy⟩
    have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
      have hnat := Nat.div_add_mod a b
      have h1 := congrArg (fun n : Nat => (n : Int)) hnat
      rw [cast_add, cast_mul] at h1
      exact h1.symm
    refine ⟨y, x - ((a / b : Nat) : Int) * y, ?_⟩
    rw [hgcd, hxy]
    have hsub : ((a % b : Nat) : Int) = (a : Int) - (b : Int) * ((a / b : Nat) : Int) := by omega
    rw [hsub]
    grind

theorem dvd_of_coprime_dvd_mul {p a b : Nat} (hcop : Nat.gcd p a = 1) (h : p ∣ a * b) : p ∣ b := by
  rcases bezout p a with ⟨x, y, hxy⟩
  rw [hcop] at hxy
  rcases h with ⟨t, ht⟩
  have hti : (a : Int) * (b : Int) = (p : Int) * (t : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) ht
    simpa [cast_mul] using this
  have hidvd : (p : Int) ∣ (b : Int) := by
    refine ⟨(b : Int) * x + (t : Int) * y, ?_⟩
    have h1 : (1 : Int) = (p : Int) * x + (a : Int) * y := by simpa using hxy
    calc (b : Int) = (b : Int) * ((p : Int) * x + (a : Int) * y) := by rw [← h1]; omega
      _ = (p : Int) * ((b : Int) * x) + ((a : Int) * (b : Int)) * y := by grind
      _ = (p : Int) * ((b : Int) * x) + ((p : Int) * (t : Int)) * y := by rw [hti]
      _ = (p : Int) * ((b : Int) * x + (t : Int) * y) := by grind
  exact Int.ofNat_dvd.mp hidvd

theorem dvd_of_prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := by
      rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | hp'
      · exact h1
      · exact absurd (hp' ▸ Nat.gcd_dvd_right p a) ha
    exact dvd_of_coprime_dvd_mul hcop h

theorem dvd_of_prime_dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero] at h
    have : p ≤ 1 := Nat.le_of_dvd (by omega) h
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases dvd_of_prime_dvd_mul hp h with h1 | h2
    · exact ih h1
    · exact h2

theorem exists_prime_dvd {m : Nat} (hm : 2 ≤ m) : ∃ q : Nat, IsPrime q ∧ q ∣ m := by
  revert hm
  refine strong_ind (P := fun m => 2 ≤ m → ∃ q : Nat, IsPrime q ∧ q ∣ m) ?_ m
  intro m ih hm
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

theorem exists_prime_dvd_mod3_eq2 {m : Nat} (hm : m % 3 = 2) :
    ∃ q : Nat, IsPrime q ∧ q ∣ m ∧ q % 3 = 2 := by
  revert hm
  refine strong_ind (P := fun m => m % 3 = 2 → ∃ q : Nat, IsPrime q ∧ q ∣ m ∧ q % 3 = 2) ?_ m
  intro m ih hm
  have hm2 : 2 ≤ m := by omega
  by_cases hpr : IsPrime m
  · exact ⟨m, hpr, Nat.dvd_refl m, hm⟩
  · have hex : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m :=
      Classical.byContradiction fun hall => hpr ⟨hm2, fun d hd =>
        Classical.byContradiction fun hne =>
          hall ⟨d, hd, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩⟩
    rcases hex with ⟨d, hd, hd1, hdm⟩
    rcases hd with ⟨e, he⟩
    have hdpos : 0 < d := by cases d with | zero => simp at he; omega | succ _ => omega
    have hepos : 0 < e := by cases e with | zero => simp at he; omega | succ _ => omega
    have he1 : e ≠ 1 := by intro h; subst h; simp at he; exact hdm he.symm
    have hdlt : d < m := by
      have : d * 1 < d * e := Nat.mul_lt_mul_of_pos_left (by omega) hdpos
      omega
    have helt : e < m := by
      have : 1 * e < d * e := Nat.mul_lt_mul_of_pos_right (by omega) hepos
      omega
    have hmod : (d * e) % 3 = 2 := he ▸ hm
    have hdm3 : d % 3 = 2 ∨ e % 3 = 2 := by
      have hmul : (d * e) % 3 = ((d % 3) * (e % 3)) % 3 := Nat.mul_mod d e 3
      rw [hmul] at hmod
      have h1 : d % 3 < 3 := Nat.mod_lt d (by omega)
      have h2 : e % 3 < 3 := Nat.mod_lt e (by omega)
      have hc : (d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2) ∧ (e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2) := by omega
      rcases hc with ⟨hd0 | hd1 | hd2, he0 | he1 | he2⟩
      · rw [hd0] at hmod; simp at hmod
      · rw [hd0] at hmod; simp at hmod
      · exact Or.inr he2
      · rw [he0] at hmod; simp at hmod
      · rw [hd1, he1] at hmod; simp at hmod
      · exact Or.inr he2
      · exact Or.inl hd2
      · exact Or.inl hd2
      · exact Or.inl hd2
    rcases hdm3 with hd2 | he2
    · rcases ih d hdlt hd2 with ⟨q, hq, hqd, hq2⟩
      exact ⟨q, hq, Nat.dvd_trans hqd ⟨e, he⟩, hq2⟩
    · rcases ih e helt he2 with ⟨q, hq, hqe, hq2⟩
      exact ⟨q, hq, Nat.dvd_trans hqe ⟨d, by rw [Nat.mul_comm]; exact he⟩, hq2⟩

/-- Modular congruence on `Int`. -/
def ZMod (m : Nat) (a b : Int) : Prop := (m : Int) ∣ (a - b)

theorem zmod_refl (m : Nat) (a : Int) : ZMod m a a := by
  unfold ZMod; simp

theorem zmod_symm {m : Nat} {a b : Int} (h : ZMod m a b) : ZMod m b a := by
  rcases h with ⟨k, hk⟩
  exact ⟨-k, by grind⟩

theorem zmod_trans {m : Nat} {a b c : Int} (h1 : ZMod m a b) (h2 : ZMod m b c) : ZMod m a c := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 + k2, by grind⟩

theorem zmod_add {m : Nat} {a b c d : Int} (h1 : ZMod m a b) (h2 : ZMod m c d) :
    ZMod m (a + c) (b + d) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 + k2, by grind⟩

theorem zmod_sub {m : Nat} {a b c d : Int} (h1 : ZMod m a b) (h2 : ZMod m c d) :
    ZMod m (a - c) (b - d) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 - k2, by grind⟩

theorem zmod_mul {m : Nat} {a b c d : Int} (h1 : ZMod m a b) (h2 : ZMod m c d) :
    ZMod m (a * c) (b * d) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 * c + b * k2, by grind⟩

theorem zmod_pow {m : Nat} {a b : Int} (h : ZMod m a b) (k : Nat) :
    ZMod m (a ^ k) (b ^ k) := by
  induction k with
  | zero => simp [Int.pow_zero]; exact zmod_refl m 1
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ]
    exact zmod_mul ih h

theorem zmod_of_dvd_mod {q m : Nat} {a b : Int} (hqm : q ∣ m) (h : ZMod m a b) : ZMod q a b := by
  rcases hqm with ⟨t, ht⟩
  rcases h with ⟨u, hu⟩
  have hti : (m : Int) = (q : Int) * (t : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) ht; simpa [cast_mul] using this
  exact ⟨(t : Int) * u, by rw [hti] at hu; grind⟩

theorem nat_dvd_of_zmod_zero {m n : Nat} (h : ZMod m (n : Int) 0) : m ∣ n := by
  unfold ZMod at h
  rw [Int.sub_zero] at h
  exact Int.ofNat_dvd.mp h

theorem int_one_pow (n : Nat) : (1 : Int) ^ n = 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Int.pow_succ, ih]; simp

theorem int_neg_one_pow_even (n : Nat) (he : n % 2 = 0) : (-1 : Int) ^ n = 1 := by
  have h2 : n = 2 * (n / 2) := by omega
  rw [h2, Int.pow_mul]
  have hsq : (-1 : Int) ^ 2 = 1 := by decide
  rw [hsq, int_one_pow]

theorem int_neg_one_pow_odd (n : Nat) (ho : n % 2 = 1) : (-1 : Int) ^ n = -1 := by
  have h2 : n = 2 * (n / 2) + 1 := by omega
  rw [h2, Int.pow_add, Int.pow_mul]
  have hsq : (-1 : Int) ^ 2 = 1 := by decide
  rw [hsq, int_one_pow]
  decide

/-! ### Binomial Coefficients, Freshman's Dream, and Fermat's Little Theorem -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n (k + 1) + binom n k

theorem binom_of_lt {m k : Nat} (h : m < k) : binom m k = 0 := by
  induction m generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ m ihm =>
    cases k with
    | zero => omega
    | succ k => simp [binom, ihm (by omega : m < k + 1), ihm (by omega : m < k)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [binom, binom_of_lt (by omega : n < n + 1), ih]

theorem binom_one (m : Nat) : binom m 1 = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [binom, ih]

theorem binom_absorption (n k : Nat) : (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      rw [binom_one (n + 2)]
      simp [binom]
    | succ k =>
      have h1 := ih (k + 1)
      have h2 := ih k
      have hstep : binom (n + 2) (k + 2) = binom (n + 1) (k + 2) + binom (n + 1) (k + 1) := rfl
      have hstep2 : binom (n + 1) (k + 1) = binom n (k + 1) + binom n k := rfl
      rw [hstep]
      have h3 : (k + 2) * (binom (n + 1) (k + 2) + binom (n + 1) (k + 1)) =
          (k + 2) * binom (n + 1) (k + 2) + (k + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1) := by
        grind
      rw [h3, h1, h2]
      have h4 : (n + 1) * binom n (k + 1) + (n + 1) * binom n k = (n + 1) * binom (n + 1) (k + 1) := by
        rw [hstep2]; grind
      have h5 : (n + 1 + 1) * binom (n + 1) (k + 1) = (n + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1) := by
        grind
      omega

theorem prime_dvd_binom {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ binom p k := by
  cases p with
  | zero => have := hp.1; omega
  | succ n =>
    cases k with
    | zero => omega
    | succ j =>
      have habs := binom_absorption n j
      have hdvd : (n + 1) ∣ (j + 1) * binom (n + 1) (j + 1) := ⟨binom n j, habs⟩
      rcases dvd_of_prime_dvd_mul hp hdvd with h1 | h2
      · have hle : n + 1 ≤ j + 1 := Nat.le_of_dvd (by omega) h1
        omega
      · exact h2

theorem sum_range_succ_int (f : Nat → Int) (n : Nat) :
    ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem sum_map_add_int {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.sum_cons, ih]; omega

theorem sum_map_mul_left_int {α : Type} (c : Int) (l : List α) (f : α → Int) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.sum_cons, ih, Int.mul_add]

theorem binomial_int (a b : Int) (n : Nat) :
    (a + b) ^ n = ((List.range (n + 1)).map (fun k => (binom n k : Int) * a ^ k * b ^ (n - k))).sum := by
  induction n with
  | zero => simp [binom]
  | succ n ih =>
    rw [Int.pow_succ, ih, Int.mul_add]
    have hmulA :
        ((List.range (n + 1)).map (fun k => (binom n k : Int) * a ^ k * b ^ (n - k))).sum * a =
        ((List.range (n + 1)).map (fun k => (binom n k : Int) * a ^ (k + 1) * b ^ (n - k))).sum := by
      rw [Int.mul_comm, ← sum_map_mul_left_int]
      congr 1
      apply List.map_congr_left
      intro k _
      rw [Int.pow_succ]; grind
    have hmulB :
        ((List.range (n + 1)).map (fun k => (binom n k : Int) * a ^ k * b ^ (n - k))).sum * b =
        ((List.range (n + 1)).map (fun k => (binom n k : Int) * a ^ k * b ^ (n + 1 - k))).sum := by
      rw [Int.mul_comm, ← sum_map_mul_left_int]
      congr 1
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub, Int.pow_succ]; grind
    rw [hmulA, hmulB]
    rw [sum_range_succ_int _ n]
    have hBsplit :
        ((List.range (n + 1)).map (fun k => (binom n k : Int) * a ^ k * b ^ (n + 1 - k))).sum =
        b ^ (n + 1) +
        ((List.range n).map (fun k => (binom n (k + 1) : Int) * a ^ (k + 1) * b ^ (n - k))).sum := by
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      simp only [binom, Int.ofNat_one, Int.pow_zero, Int.mul_one, Int.one_mul, Nat.sub_zero]
      congr 1
      congr 1
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply]
      have : n + 1 - (k + 1) = n - k := by omega
      rw [this]
    rw [hBsplit]
    have hRHS :
        ((List.range (n + 2)).map (fun k => (binom (n + 1) k : Int) * a ^ k * b ^ (n + 1 - k))).sum =
        b ^ (n + 1) +
        ((List.range n).map (fun k => (binom (n + 1) (k + 1) : Int) * a ^ (k + 1) * b ^ (n - k))).sum +
        a ^ (n + 1) := by
      rw [sum_range_succ_int _ (n + 1), binom_self (n + 1)]
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      simp only [binom, Int.ofNat_one, Int.pow_zero, Int.mul_one, Int.one_mul, Nat.sub_zero, Nat.sub_self]
      congr 1
      congr 1
      congr 1
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply]
      have : n + 1 - (k + 1) = n - k := by omega
      rw [this]
      rfl
    rw [hRHS]
    have hmid :
        ((List.range n).map (fun k => (binom n k : Int) * a ^ (k + 1) * b ^ (n - k))).sum +
        ((List.range n).map (fun k => (binom n (k + 1) : Int) * a ^ (k + 1) * b ^ (n - k))).sum =
        ((List.range n).map (fun k => (binom (n + 1) (k + 1) : Int) * a ^ (k + 1) * b ^ (n - k))).sum := by
      rw [← sum_map_add_int]
      congr 1
      apply List.map_congr_left
      intro k _
      have hb : binom (n + 1) (k + 1) = binom n (k + 1) + binom n k := rfl
      rw [hb]
      have hcast : ((binom n (k + 1) + binom n k : Nat) : Int) = (binom n (k + 1) : Int) + (binom n k : Int) := by omega
      rw [hcast]
      grind
    simp only [binom_self, Int.ofNat_one, Int.one_mul, Nat.sub_self, Int.pow_zero, Int.mul_one]
    omega

theorem dvd_sum_of_forall_dvd (m : Int) (l : List Int) (h : ∀ x ∈ l, m ∣ x) : m ∣ l.sum := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a t ih =>
    rw [List.sum_cons]
    rcases h a (by simp) with ⟨k1, hk1⟩
    rcases ih (fun x hx => h x (by simp [hx])) with ⟨k2, hk2⟩
    exact ⟨k1 + k2, by grind⟩

theorem freshman_dream_int {p : Nat} (hp : IsPrime p) (a b : Int) :
    ZMod p ((a + b) ^ p) (a ^ p + b ^ p) := by
  have hp2 : 2 ≤ p := hp.1
  rw [binomial_int a b p]
  cases p with
  | zero => omega
  | succ m =>
    rw [sum_range_succ_int _ (m + 1), binom_self (m + 1)]
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [binom, Int.ofNat_one, Int.pow_zero, Int.mul_one, Int.one_mul, Nat.sub_zero, Nat.sub_self]
    unfold ZMod
    have hdiff :
        b ^ (m + 1) +
          ((List.range m).map ((fun k => (binom (m + 1) k : Int) * a ^ k * b ^ (m + 1 - k)) ∘ Nat.succ)).sum +
          a ^ (m + 1) - (a ^ (m + 1) + b ^ (m + 1)) =
        ((List.range m).map ((fun k => (binom (m + 1) k : Int) * a ^ k * b ^ (m + 1 - k)) ∘ Nat.succ)).sum := by
      omega
    rw [hdiff]
    apply dvd_sum_of_forall_dvd
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    simp only [Function.comp_apply]
    have hd : (m + 1) ∣ binom (m + 1) (j + 1) := prime_dvd_binom hp (by omega) (by omega)
    rcases hd with ⟨t, ht⟩
    have hti : (binom (m + 1) (j + 1) : Int) = ((m + 1 : Nat) : Int) * (t : Int) := by
      have := congrArg (fun n : Nat => (n : Int)) ht; simpa [cast_mul] using this
    exact ⟨(t : Int) * a ^ (j + 1) * b ^ (m + 1 - (j + 1)), by rw [hti]; grind⟩

theorem fermat_pow_nat {p : Nat} (hp : IsPrime p) (a : Nat) :
    ZMod p ((a : Int) ^ p) (a : Int) := by
  induction a with
  | zero =>
    have hp1 : 1 ≤ p := by have := hp.1; omega
    have hz : (0 : Int) ^ p = 0 := by
      cases p with | zero => omega | succ m => simp [Int.pow_succ]
    rw [Int.ofNat_zero, hz]
    exact zmod_refl p 0
  | succ a ih =>
    have hcast : ((a + 1 : Nat) : Int) = (a : Int) + 1 := by omega
    rw [hcast]
    have h1 := freshman_dream_int hp (a : Int) 1
    rw [int_one_pow] at h1
    exact zmod_trans h1 (zmod_add ih (zmod_refl p 1))

theorem fermat_little {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    ZMod p ((a : Int) ^ (p - 1)) 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hf := fermat_pow_nat hp a
  unfold ZMod at hf ⊢
  have hfac : (a : Int) ^ p - (a : Int) = (a : Int) * ((a : Int) ^ (p - 1) - 1) := by
    have hp1 : p = (p - 1) + 1 := by omega
    conv => lhs; rw [hp1, Int.pow_succ]
    grind
  rw [hfac] at hf
  have hcop : Nat.gcd p a = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | hp'
    · exact h1
    · exact absurd (hp' ▸ Nat.gcd_dvd_right p a) hnd
  rcases bezout p a with ⟨x, y, hxy⟩
  rw [hcop] at hxy
  have h1 : (1 : Int) = (p : Int) * x + (a : Int) * y := by simpa using hxy
  rcases hf with ⟨t, ht⟩
  refine ⟨((a : Int) ^ (p - 1) - 1) * x + t * y, ?_⟩
  calc ((a : Int) ^ (p - 1) - 1)
      = ((a : Int) ^ (p - 1) - 1) * ((p : Int) * x + (a : Int) * y) := by rw [← h1]; omega
    _ = (p : Int) * (((a : Int) ^ (p - 1) - 1) * x) +
        ((a : Int) * ((a : Int) ^ (p - 1) - 1)) * y := by grind
    _ = (p : Int) * (((a : Int) ^ (p - 1) - 1) * x) + ((p : Int) * t) * y := by rw [ht]
    _ = (p : Int) * (((a : Int) ^ (p - 1) - 1) * x + t * y) := by grind

/-! ### Part 2: Universal Structural Reduction for Any Superdivisor -/

theorem superdivisor_reduced {n k : Nat} (hn : 1 ≤ n) (hs : IsSuperdivisor n k) :
    let d := n / k
    let m := k + 1
    1 ≤ d ∧ k * d = n ∧
    ZMod m ((d : Int) ^ (d - 1)) 1 ∧
    ZMod m ((d : Int) ^ (n - 1)) (-1) ∧
    ZMod m (((k : Int) ^ d) * ((d : Int) ^ (d - 1))) (-1) := by
  rcases hs with ⟨hk1, hkn, h1, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  let d := n / k
  have hkd : k * d = n := Nat.mul_div_cancel' hkn
  have hd1 : 1 ≤ d := by
    cases h : d with
    | zero => rw [h] at hkd; simp at hkd; omega
    | succ _ => omega
  have hdn : d + n = d * (k + 1) := by
    rw [← hkd]; grind
  have hc1 : (k + 1) ∣ (d ^ (d - 1) + k) := by
    rw [hdn] at h1
    have hlhs : d ^ d + n = d * (d ^ (d - 1) + k) := by
      have hpow : d ^ d = d ^ (d - 1) * d := nat_pow_pred_mul d d hd1
      rw [hpow, ← hkd]; grind
    rw [hlhs] at h1
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) h1
  have hc2 : (k + 1) ∣ (d ^ (n - 1) + 1) := by
    rw [hdn] at h2
    have hlhs : d ^ n + d = d * (d ^ (n - 1) + 1) := by
      have hpow : d ^ n = d ^ (n - 1) * d := nat_pow_pred_mul d n hn
      rw [hpow]; grind
    rw [hlhs] at h2
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) h2
  have hc3 : (k + 1) ∣ (k ^ d * d ^ (d - 1) + 1) := by
    rw [hdn] at h3
    have hlhs : n ^ d + d = d * (k ^ d * d ^ (d - 1) + 1) := by
      have hpow : d ^ d = d ^ (d - 1) * d := nat_pow_pred_mul d d hd1
      rw [← hkd, Nat.mul_pow, hpow]; grind
    rw [hlhs] at h3
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) h3
  refine ⟨hd1, hkd, ?_, ?_, ?_⟩
  · rcases hc1 with ⟨t, ht⟩
    refine ⟨(t : Int) - 1, ?_⟩
    have hti : (d : Int) ^ (d - 1) + (k : Int) = ((k + 1 : Nat) : Int) * (t : Int) := by
      have := congrArg (fun x : Nat => (x : Int)) ht
      simpa [cast_add, cast_mul, cast_pow] using this
    have hkcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    grind
  · rcases hc2 with ⟨t, ht⟩
    refine ⟨(t : Int), ?_⟩
    have hti : (d : Int) ^ (n - 1) + 1 = ((k + 1 : Nat) : Int) * (t : Int) := by
      have := congrArg (fun x : Nat => (x : Int)) ht
      simpa [cast_add, cast_mul, cast_pow] using this
    grind
  · rcases hc3 with ⟨t, ht⟩
    refine ⟨(t : Int), ?_⟩
    have hti : (k : Int) ^ d * (d : Int) ^ (d - 1) + 1 = ((k + 1 : Nat) : Int) * (t : Int) := by
      have := congrArg (fun x : Nat => (x : Int)) ht
      simpa [cast_add, cast_mul, cast_pow] using this
    grind

theorem superdivisor_even_implies_d_odd_ge3 {n k : Nat} (hn4 : 4 ≤ n) (heven : n % 2 = 0)
    (hs : IsSuperdivisor n k) :
    let d := n / k
    d % 2 = 1 ∧ 3 ≤ d ∧ k % 2 = 0 ∧ 2 ≤ k := by
  have hred := superdivisor_reduced (by omega) hs
  rcases hred with ⟨hd1, hkd, hm1, hm2, hm3⟩
  dsimp only at hd1 hkd hm1 hm2 hm3 ⊢
  change (n / k) % 2 = 1 ∧ 3 ≤ (n / k) ∧ k % 2 = 0 ∧ 2 ≤ k
  have hd_ne1 : n / k ≠ 1 := by
    intro h1
    rw [h1] at hkd hm2
    have hkn : k = n := by omega
    rw [Int.ofNat_one, int_one_pow] at hm2
    have h2 : (k + 1) ∣ 2 := by
      rcases hm2 with ⟨t, ht⟩
      exact Int.ofNat_dvd.mp ⟨t, by omega⟩
    have : k + 1 ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  have hd_odd : (n / k) % 2 = 1 :=
    Classical.byContradiction fun hde => by
      have hd_ev : (n / k) % 2 = 0 := by omega
      have hk_neg : ZMod (k + 1) (k : Int) (-1) := by
        refine ⟨1, ?_⟩
        have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
        omega
      have hk_pow : ZMod (k + 1) ((k : Int) ^ (n / k)) 1 := by
        have hp := zmod_pow hk_neg (n / k)
        rw [int_neg_one_pow_even (n / k) hd_ev] at hp
        exact hp
      have hprod := zmod_mul hk_pow hm1
      rw [Int.one_mul] at hprod
      have h1neg1 := zmod_trans (zmod_symm hprod) hm3
      have h2dvd : (k + 1) ∣ 2 := by
        rcases h1neg1 with ⟨t, ht⟩
        exact Int.ofNat_dvd.mp ⟨t, by omega⟩
      have hk1 : 1 ≤ k := hs.1
      have hle : k + 1 ≤ 2 := Nat.le_of_dvd (by omega) h2dvd
      have hkeq1 : k = 1 := by omega
      have hdn : n / k = n := by rw [hkeq1, Nat.div_one]
      rw [hkeq1, Nat.div_one] at hm1
      have h2d : (2 : Int) ∣ (n : Int) ^ (n - 1) := by
        have hn_sub : n - 1 = (n - 2) + 1 := by omega
        rw [hn_sub, Int.pow_succ]
        have : (2 : Int) ∣ (n : Int) := ⟨(n / 2 : Int), by omega⟩
        rcases this with ⟨u, hu⟩
        exact ⟨(n : Int) ^ (n - 2) * u, by rw [hu]; grind⟩
      rcases h2d with ⟨u, hu⟩
      rcases hm1 with ⟨v, hv⟩
      have h2 : ((1 + 1 : Nat) : Int) = 2 := rfl
      rw [h2] at hv
      omega
  have hd3 : 3 ≤ n / k := by omega
  have hk_ev : k % 2 = 0 := by
    have : (k * (n / k)) % 2 = 0 := by rw [hkd]; exact heven
    rw [Nat.mul_mod, hd_odd] at this
    omega
  have hk2 : 2 ≤ k := by have := hs.1; omega
  exact ⟨hd_odd, hd3, hk_ev, hk2⟩

/-! ### Part 3: Full Proof of OEIS A254748 Conjecture 2 (and Strictly Stronger `p + 1` Theorem) -/

/-- **Main Theorem 1 (Strictly stronger than OEIS A254748 Conjecture 2)**:
For EVERY odd prime `p`, the number `p + 1` has NO superdivisor. -/
theorem prime_succ_no_superdivisor (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1) :
    IsZeroSuperdivisor (p + 1) := by
  intro k hs
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hev : (p + 1) % 2 = 0 := by omega
  have hstruct := superdivisor_even_implies_d_odd_ge3 (by omega) hev hs
  rcases hstruct with ⟨hd_odd, hd3, hk_ev, hk2⟩
  have hred := superdivisor_reduced (by omega) hs
  rcases hred with ⟨hd1, hkd, hm1, hm2, _⟩
  let d := (p + 1) / k
  let m := k + 1
  have hm3 : 3 ≤ m := by omega
  have h3k : 3 * k ≤ p + 1 := by
    have h1 : 3 * k ≤ (p + 1) / k * k := Nat.mul_le_mul_right k hd3
    have h2 : (p + 1) / k * k = p + 1 := by rw [Nat.mul_comm]; exact hkd
    omega
  have hmltp : m < p := by omega
  rcases exists_prime_dvd (by omega : 2 ≤ m) with ⟨q, hq, hqm⟩
  have hqle : q ≤ m := Nat.le_of_dvd (by omega) hqm
  have hqltp : q < p := by omega
  have hq_odd : q % 2 = 1 :=
    Classical.byContradiction fun hqe => by
      have hq2 : q = 2 := by
        have : 2 ∣ q := ⟨q / 2, by omega⟩
        rcases hq.2 2 this with h1 | h2
        · omega
        · exact h2.symm
      subst hq2
      rcases hqm with ⟨t, ht⟩
      omega
  have hq3 : 3 ≤ q := by have := hq.1; omega
  have hdp_neg1 : ZMod q ((d : Int) ^ p) (-1) := by
    rw [Nat.add_sub_cancel] at hm2
    exact zmod_of_dvd_mod hqm hm2
  have hqnd : ¬ q ∣ d := by
    intro hqd
    have hqdp : (q : Int) ∣ (d : Int) ^ p := by
      have hp1 : p = (p - 1) + 1 := by omega
      rw [hp1, Int.pow_succ]
      rcases hqd with ⟨t, ht⟩
      have hti : (d : Int) = (q : Int) * (t : Int) := by
        have := congrArg (fun x : Nat => (x : Int)) ht; simpa [cast_mul] using this
      exact ⟨(d : Int) ^ (p - 1) * (t : Int), by rw [hti]; grind⟩
    rcases hqdp with ⟨u, hu⟩
    rcases hdp_neg1 with ⟨v, hv⟩
    have hq1 : q ∣ 1 := Int.ofNat_dvd.mp ⟨v - u, by grind⟩
    have : q ≤ 1 := Nat.le_of_dvd (by omega) hq1
    omega
  have hflt : ZMod q ((d : Int) ^ (q - 1)) 1 := fermat_little hq hqnd
  have hd2p : ZMod q ((d : Int) ^ (2 * p)) 1 := by
    rw [Nat.mul_comm, Int.pow_mul]
    have hsq := zmod_pow hdp_neg1 2
    have h1 : (-1 : Int) ^ 2 = 1 := by decide
    rw [h1] at hsq
    exact hsq
  have hcop : Nat.gcd p (q - 1) = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_left p (q - 1)) with h1 | hp'
    · exact h1
    · exfalso
      have hpdvd : p ∣ (q - 1) := hp' ▸ Nat.gcd_dvd_right p (q - 1)
      have hle : p ≤ q - 1 := Nat.le_of_dvd (by omega) hpdvd
      omega
  -- Obtain non-negative Bezout coefficients: u * p = v * (q - 1) + 1
  have hbez_nat : ∃ u v : Nat, u * p = v * (q - 1) + 1 := by
    rcases bezout p (q - 1) with ⟨A, B, hAB⟩
    rw [hcop] at hAB
    have h1 : (1 : Int) = (p : Int) * A + ((q - 1 : Nat) : Int) * B := by simpa using hAB
    let M : Int := ((q - 1 : Nat) : Int)
    have hMpos : 0 < M := by omega
    let uInt : Int := A % M
    have hmod_nonneg : 0 ≤ uInt := Int.emod_nonneg A (by omega)
    let s : Int := A / M
    have hsA : A = M * s + uInt := by
      have := Int.emod_add_mul_ediv A M
      simp only [s, uInt]
      omega
    have hu_pos : 1 ≤ uInt :=
      Classical.byContradiction fun hle => by
        have hu0 : uInt = 0 := by omega
        have hAs : A = M * s := by omega
        have hM1 : M ∣ 1 := ⟨(p : Int) * s + B, by rw [hAs] at h1; grind⟩
        have hq1 : (q - 1) ∣ 1 := Int.ofNat_dvd.mp hM1
        have : q - 1 ≤ 1 := Nat.le_of_dvd (by omega) hq1
        omega
    let vInt : Int := -((p : Int) * s + B)
    have hv_eq : (p : Int) * uInt = M * vInt + 1 := by
      have : (1 : Int) = (p : Int) * (M * s + uInt) + M * B := by rw [← hsA]; exact h1
      grind
    have hv_nonneg : 0 ≤ vInt := by
      have hpu : 1 ≤ (p : Int) * uInt := by
        have h1p : (1 : Int) ≤ (p : Int) := by omega
        have hpu' : (1 : Int) * uInt ≤ (p : Int) * uInt := Int.mul_le_mul_of_nonneg_right h1p (by omega)
        omega
      exact Classical.byContradiction fun hneg => by
        have : M * vInt < 0 := Int.mul_neg_of_pos_of_neg hMpos (by omega)
        omega
    refine ⟨uInt.toNat, vInt.toNat, ?_⟩
    have hu_cast : (uInt.toNat : Int) = uInt := Int.toNat_of_nonneg (by omega)
    have hv_cast : (vInt.toNat : Int) = vInt := Int.toNat_of_nonneg hv_nonneg
    have hfinal : ((uInt.toNat * p : Nat) : Int) = ((vInt.toNat * (q - 1) + 1 : Nat) : Int) := by
      simp only [cast_add, cast_mul, hu_cast, hv_cast]
      grind
    exact Int.ofNat.inj hfinal
  rcases hbez_nat with ⟨u, v, huv⟩
  -- Deduce d^2 ≡ 1 (mod q)
  have hd2 : ZMod q ((d : Int) ^ 2) 1 := by
    have hexp : 2 * u * p = 2 * v * (q - 1) + 2 := by grind
    have hL : ZMod q ((d : Int) ^ (2 * u * p)) 1 := by
      have : 2 * u * p = (2 * p) * u := by grind
      rw [this, Int.pow_mul]
      have hp := zmod_pow hd2p u
      rw [int_one_pow] at hp
      exact hp
    have hR : ZMod q ((d : Int) ^ (2 * v * (q - 1) + 2)) ((d : Int) ^ 2) := by
      rw [Int.pow_add, Nat.mul_comm (2 * v) (q - 1), Int.pow_mul]
      have h1v : ZMod q (((d : Int) ^ (q - 1)) ^ (2 * v)) 1 := by
        have hp := zmod_pow hflt (2 * v)
        rw [int_one_pow] at hp
        exact hp
      have hm := zmod_mul h1v (zmod_refl q ((d : Int) ^ 2))
      rw [Int.one_mul] at hm
      exact hm
    rw [hexp] at hL
    exact zmod_trans (zmod_symm hR) hL
  -- Thus q ∣ (d - 1) * (d + 1)
  have hq_dvd_prod : q ∣ (d - 1) * (d + 1) := by
    apply nat_dvd_of_zmod_zero
    unfold ZMod at hd2 ⊢
    have hcast : (((d - 1) * (d + 1) : Nat) : Int) = (d : Int) ^ 2 - 1 := by
      have h1 : ((d - 1 : Nat) : Int) = (d : Int) - 1 := by omega
      have h2 : ((d + 1 : Nat) : Int) = (d : Int) + 1 := by omega
      rw [cast_mul, h1, h2]
      grind
    rw [hcast, Int.sub_zero]
    exact hd2
  rcases dvd_of_prime_dvd_mul hq hq_dvd_prod with hqm1 | hqp1
  · have hd1mod : ZMod q (d : Int) 1 := by
      rcases hqm1 with ⟨t, ht⟩
      refine ⟨(t : Int), ?_⟩
      have hti : ((d - 1 : Nat) : Int) = (q : Int) * (t : Int) := by
        have := congrArg (fun x : Nat => (x : Int)) ht; simpa [cast_mul] using this
      omega
    have hdp1 := zmod_pow hd1mod p
    rw [int_one_pow] at hdp1
    have h2 : ZMod q 1 (-1) := zmod_trans (zmod_symm hdp1) hdp_neg1
    rcases h2 with ⟨t, ht⟩
    have hq2 : q ∣ 2 := Int.ofNat_dvd.mp ⟨t, by omega⟩
    have : q ≤ 2 := Nat.le_of_dvd (by omega) hq2
    omega
  · have hqp : q ∣ p := by
      rcases hqm with ⟨a, ha⟩
      rcases hqp1 with ⟨b, hb⟩
      have hid : p + (d + 1) = m * d := by
        have hmd : m * d = k * d + d := by simp only [m]; grind
        have hkd' : k * d = p + 1 := hkd
        omega
      have hq_lhs : q ∣ (p + (d + 1)) := by
        rw [hid]
        exact ⟨a * d, by rw [ha]; grind⟩
      rcases hq_lhs with ⟨c, hc⟩
      refine ⟨c - b, ?_⟩
      have : q * b + p = q * c := by omega
      have : p = q * c - q * b := by omega
      rw [this, ← Nat.mul_sub_left_distrib]
    rcases hp.2 q hqp with h1 | hpeq
    · omega
    · omega

/-- **Corollary (OEIS A254748 Conjecture 2 — COMPLETELY PROVED)**:
Every average `p + 1` of a twin prime pair `(p, p + 2)` has NO superdivisor. -/
theorem twin_prime_avg_no_superdivisor (p : Nat) (hp : IsPrime p) (hp2 : IsPrime (p + 2)) :
    IsZeroSuperdivisor (p + 1) := by
  have hodd : p % 2 = 1 :=
    Classical.byContradiction fun he => by
      have hp_eq2 : p = 2 := by
        have : 2 ∣ p := ⟨p / 2, by omega⟩
        rcases hp.2 2 this with h1 | h2
        · omega
        · exact h2.symm
      subst hp_eq2
      have h24 : 2 ∣ 4 := ⟨2, rfl⟩
      rcases hp2.2 2 h24 with h1 | h2 <;> omega
  exact prime_succ_no_superdivisor p hp hodd

/-! ### Part 4: Eisenstein Ring `Z[ω]` Proof of `(-3)^((r-1)/2) ≡ -1 (mod r)` for `r ≡ 5 (mod 6)` -/

structure Eis where
  a : Int
  b : Int
  deriving DecidableEq

def Eis.add (x y : Eis) : Eis := ⟨x.a + y.a, x.b + y.b⟩
def Eis.mul (x y : Eis) : Eis := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def Eis.one : Eis := ⟨1, 0⟩
def Eis.zero : Eis := ⟨0, 0⟩
def Eis.smul (c : Int) (x : Eis) : Eis := ⟨c * x.a, c * x.b⟩

def Eis.pow (x : Eis) : Nat → Eis
  | 0 => Eis.one
  | n + 1 => Eis.mul (Eis.pow x n) x

def Eis.sum : List Eis → Eis
  | [] => Eis.zero
  | x :: xs => Eis.add x (Eis.sum xs)

def Eis.Mod (r : Nat) (x y : Eis) : Prop :=
  ZMod r x.a y.a ∧ ZMod r x.b y.b

theorem Eis.add_assoc (x y z : Eis) : Eis.add (Eis.add x y) z = Eis.add x (Eis.add y z) := by
  cases x; cases y; cases z; simp [Eis.add]; omega

theorem Eis.add_zero (x : Eis) : Eis.add x Eis.zero = x := by
  cases x; simp [Eis.add, Eis.zero]

theorem Eis.zero_add (x : Eis) : Eis.add Eis.zero x = x := by
  cases x; simp [Eis.add, Eis.zero]

theorem Eis.mul_comm (x y : Eis) : Eis.mul x y = Eis.mul y x := by
  cases x; cases y; simp [Eis.mul]; grind

theorem Eis.mul_assoc (x y z : Eis) : Eis.mul (Eis.mul x y) z = Eis.mul x (Eis.mul y z) := by
  cases x; cases y; cases z; simp [Eis.mul]; grind

theorem Eis.mul_one (x : Eis) : Eis.mul x Eis.one = x := by
  cases x; simp [Eis.mul, Eis.one]

theorem Eis.one_mul (x : Eis) : Eis.mul Eis.one x = x := by
  cases x; simp [Eis.mul, Eis.one]

theorem Eis.mul_add (x y z : Eis) : Eis.mul x (Eis.add y z) = Eis.add (Eis.mul x y) (Eis.mul x z) := by
  cases x; cases y; cases z; simp [Eis.mul, Eis.add]; grind

theorem Eis.add_mul (x y z : Eis) : Eis.mul (Eis.add x y) z = Eis.add (Eis.mul x z) (Eis.mul y z) := by
  cases x; cases y; cases z; simp [Eis.mul, Eis.add]; grind

theorem Eis.add_smul (c d : Int) (x : Eis) : Eis.smul (c + d) x = Eis.add (Eis.smul c x) (Eis.smul d x) := by
  cases x; simp [Eis.smul, Eis.add]; grind

theorem Eis.smul_mul_left (c : Int) (x y : Eis) : Eis.mul (Eis.smul c x) y = Eis.smul c (Eis.mul x y) := by
  cases x; cases y; simp [Eis.smul, Eis.mul]; grind

theorem Eis.one_smul (x : Eis) : Eis.smul 1 x = x := by
  cases x; simp [Eis.smul]

theorem Eis.pow_add (x : Eis) (m n : Nat) : Eis.pow x (m + n) = Eis.mul (Eis.pow x m) (Eis.pow x n) := by
  induction n with
  | zero => simp [Eis.pow, Eis.mul_one]
  | succ n ih => rw [Nat.add_succ, Eis.pow, Eis.pow, ih, Eis.mul_assoc]

theorem Eis.pow_mul (x : Eis) (m n : Nat) : Eis.pow x (m * n) = Eis.pow (Eis.pow x m) n := by
  induction n with
  | zero => simp [Eis.pow]
  | succ n ih => rw [Nat.mul_succ, Eis.pow_add, Eis.pow, ih]

theorem Eis.sum_append (l₁ l₂ : List Eis) : Eis.sum (l₁ ++ l₂) = Eis.add (Eis.sum l₁) (Eis.sum l₂) := by
  induction l₁ with
  | nil => simp [Eis.sum, Eis.zero_add]
  | cons a t ih => simp [Eis.sum, ih, Eis.add_assoc]

theorem Eis.sum_map_add {α : Type} (l : List α) (f g : α → Eis) :
    Eis.sum (l.map (fun x => Eis.add (f x) (g x))) = Eis.add (Eis.sum (l.map f)) (Eis.sum (l.map g)) := by
  induction l with
  | nil => simp [Eis.sum, Eis.add, Eis.zero]
  | cons a t ih =>
    simp only [List.map_cons, Eis.sum, ih]
    cases f a; cases g a; cases Eis.sum (t.map f); cases Eis.sum (t.map g)
    simp [Eis.add]; omega

theorem Eis.sum_mul_right (l : List Eis) (c : Eis) :
    Eis.mul (Eis.sum l) c = Eis.sum (l.map (fun x => Eis.mul x c)) := by
  induction l with
  | nil => cases c; simp [Eis.sum, Eis.zero, Eis.mul]
  | cons a t ih => simp [Eis.sum, Eis.add_mul, ih]

theorem Eis.binomial (x y : Eis) (n : Nat) :
    Eis.pow (Eis.add x y) n =
      Eis.sum ((List.range (n + 1)).map (fun k => Eis.smul (binom n k : Int) (Eis.mul (Eis.pow x k) (Eis.pow y (n - k))))) := by
  induction n with
  | zero => simp [Eis.pow, Eis.sum, binom, Eis.one_smul, Eis.mul_one, Eis.add_zero]
  | succ n ih =>
    rw [Eis.pow, ih, Eis.mul_add]
    have hmulX :
        Eis.mul (Eis.sum ((List.range (n + 1)).map
            (fun k => Eis.smul (binom n k : Int) (Eis.mul (Eis.pow x k) (Eis.pow y (n - k)))))) x =
        Eis.sum ((List.range (n + 1)).map
            (fun k => Eis.smul (binom n k : Int) (Eis.mul (Eis.pow x (k + 1)) (Eis.pow y (n - k))))) := by
      rw [Eis.sum_mul_right, List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply, Eis.smul_mul_left, Eis.pow]
      congr 1
      rw [Eis.mul_assoc, Eis.mul_comm (Eis.pow y (n - k)) x, ← Eis.mul_assoc]
    have hmulY :
        Eis.mul (Eis.sum ((List.range (n + 1)).map
            (fun k => Eis.smul (binom n k : Int) (Eis.mul (Eis.pow x k) (Eis.pow y (n - k)))))) y =
        Eis.sum ((List.range (n + 1)).map
            (fun k => Eis.smul (binom n k : Int) (Eis.mul (Eis.pow x k) (Eis.pow y (n + 1 - k))))) := by
      rw [Eis.sum_mul_right, List.map_map]
      congr 1
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      simp only [Function.comp_apply, Eis.smul_mul_left]
      congr 1
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub, Eis.pow, Eis.mul_assoc]
    rw [hmulX, hmulY]
    have hXsplit :
        Eis.sum ((List.range (n + 1)).map
            (fun k => Eis.smul (binom n k : Int) (Eis.mul (Eis.pow x (k + 1)) (Eis.pow y (n - k))))) =
        Eis.add
          (Eis.sum ((List.range n).map
            (fun k => Eis.smul (binom n k : Int) (Eis.mul (Eis.pow x (k + 1)) (Eis.pow y (n - k))))))
          (Eis.pow x (n + 1)) := by
      rw [List.range_succ, List.map_append, Eis.sum_append]
      simp [Eis.sum, binom_self, Eis.one_smul, Eis.pow, Eis.mul_one, Eis.add_zero]
    have hYsplit :
        Eis.sum ((List.range (n + 1)).map
            (fun k => Eis.smul (binom n k : Int) (Eis.mul (Eis.pow x k) (Eis.pow y (n + 1 - k))))) =
        Eis.add (Eis.pow y (n + 1))
          (Eis.sum ((List.range n).map
            (fun k => Eis.smul (binom n (k + 1) : Int) (Eis.mul (Eis.pow x (k + 1)) (Eis.pow y (n - k)))))) := by
      rw [List.range_succ_eq_map, List.map_cons, Eis.sum, List.map_map]
      simp only [binom, Int.ofNat_one, Eis.one_smul, Eis.pow, Eis.one_mul, Nat.sub_zero]
      congr 1
      congr 1
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply]
      have : n + 1 - (k + 1) = n - k := by omega
      rw [this]; rfl
    have hRHS :
        Eis.sum ((List.range (n + 2)).map
            (fun k => Eis.smul (binom (n + 1) k : Int) (Eis.mul (Eis.pow x k) (Eis.pow y (n + 1 - k))))) =
        Eis.add (Eis.add (Eis.pow y (n + 1))
          (Eis.sum ((List.range n).map
            (fun k => Eis.smul (binom (n + 1) (k + 1) : Int) (Eis.mul (Eis.pow x (k + 1)) (Eis.pow y (n - k)))))))
          (Eis.pow x (n + 1)) := by
      rw [List.range_succ, List.map_append, Eis.sum_append]
      simp only [List.map_cons, List.map_nil, Eis.sum, binom_self, Int.ofNat_one, Eis.one_smul,
                 Nat.sub_self, Eis.pow, Eis.mul_one, Eis.add_zero]
      congr 1
      rw [List.range_succ_eq_map, List.map_cons, Eis.sum, List.map_map]
      simp only [binom, Int.ofNat_one, Eis.one_smul, Eis.pow, Eis.one_mul, Nat.sub_zero]
      congr 1
      congr 1
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply]
      have : n + 1 - (k + 1) = n - k := by omega
      rw [this]; rfl
    rw [hXsplit, hYsplit, hRHS]
    have hmid :
        Eis.add
          (Eis.sum ((List.range n).map
            (fun k => Eis.smul (binom n k : Int) (Eis.mul (Eis.pow x (k + 1)) (Eis.pow y (n - k))))))
          (Eis.sum ((List.range n).map
            (fun k => Eis.smul (binom n (k + 1) : Int) (Eis.mul (Eis.pow x (k + 1)) (Eis.pow y (n - k)))))) =
        Eis.sum ((List.range n).map
            (fun k => Eis.smul (binom (n + 1) (k + 1) : Int) (Eis.mul (Eis.pow x (k + 1)) (Eis.pow y (n - k))))) := by
      rw [← Eis.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro k _
      rw [← Eis.add_smul]
      have hb : binom (n + 1) (k + 1) = binom n (k + 1) + binom n k := rfl
      rw [hb]
      have : (binom n k : Int) + (binom n (k + 1) : Int) = ((binom n (k + 1) + binom n k : Nat) : Int) := by omega
      rw [this]
    rw [← hmid]
    cases Eis.sum ((List.range n).map (fun k => Eis.smul (binom n k : Int) (Eis.mul (Eis.pow x (k + 1)) (Eis.pow y (n - k)))))
    cases Eis.sum ((List.range n).map (fun k => Eis.smul (binom n (k + 1) : Int) (Eis.mul (Eis.pow x (k + 1)) (Eis.pow y (n - k)))))
    cases Eis.pow x (n + 1)
    cases Eis.pow y (n + 1)
    simp [Eis.add]; omega

theorem Eis.mod_zero_sum {r : Nat} (l : List Eis) (h : ∀ x ∈ l, Eis.Mod r x Eis.zero) :
    Eis.Mod r (Eis.sum l) Eis.zero := by
  induction l with
  | nil => exact ⟨zmod_refl r 0, zmod_refl r 0⟩
  | cons a t ih =>
    rcases h a (by simp) with ⟨ha1, ha2⟩
    rcases ih (fun x hx => h x (by simp [hx])) with ⟨ht1, ht2⟩
    refine ⟨?_, ?_⟩
    · have := zmod_add ha1 ht1; simpa [Eis.sum, Eis.add, Eis.zero] using this
    · have := zmod_add ha2 ht2; simpa [Eis.sum, Eis.add, Eis.zero] using this

theorem Eis.freshman_dream {r : Nat} (hr : IsPrime r) (x y : Eis) :
    Eis.Mod r (Eis.pow (Eis.add x y) r) (Eis.add (Eis.pow x r) (Eis.pow y r)) := by
  have hr2 : 2 ≤ r := hr.1
  rw [Eis.binomial x y r]
  cases r with
  | zero => omega
  | succ m =>
    rw [List.range_succ, List.map_append, Eis.sum_append]
    rw [List.range_succ_eq_map, List.map_cons, Eis.sum, List.map_map]
    simp only [List.map_cons, List.map_nil, Eis.sum, binom_self, Int.ofNat_one,
               Eis.one_smul, Nat.sub_zero, Nat.sub_self, Eis.pow, Eis.mul_one, Eis.one_mul, Eis.add_zero]
    have hb0 : binom (m + 1) 0 = 1 := rfl
    rw [hb0, Int.ofNat_one, Eis.one_smul]
    let mid := Eis.sum ((List.range m).map
      ((fun k => Eis.smul (binom (m + 1) k : Int) (Eis.mul (Eis.pow x k) (Eis.pow y (m + 1 - k)))) ∘ Nat.succ))
    have hmid : Eis.Mod (m + 1) mid Eis.zero := by
      apply Eis.mod_zero_sum
      intro z hz
      rw [List.mem_map] at hz
      rcases hz with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      simp only [Function.comp_apply]
      have hd : (m + 1) ∣ binom (m + 1) (j + 1) := prime_dvd_binom hr (by omega) (by omega)
      rcases hd with ⟨t, ht⟩
      have hti : (binom (m + 1) (j + 1) : Int) = ((m + 1 : Nat) : Int) * (t : Int) := by
        have := congrArg (fun n : Nat => (n : Int)) ht; simpa [cast_mul] using this
      let w := Eis.mul (Eis.pow x (j + 1)) (Eis.pow y (m + 1 - (j + 1)))
      refine ⟨⟨(t : Int) * w.a, ?_⟩, ⟨(t : Int) * w.b, ?_⟩⟩ <;>
        (simp only [Eis.smul, Eis.zero, Int.sub_zero]; rw [hti]; grind)
    rcases hmid with ⟨hm1, hm2⟩
    unfold Eis.Mod ZMod at hm1 hm2 ⊢
    simp only [Eis.add, Eis.zero, Int.sub_zero] at hm1 hm2 ⊢
    refine ⟨?_, ?_⟩
    · have : (Eis.mul (Eis.pow y m) y).a + mid.a + (Eis.mul (Eis.pow x m) x).a -
          ((Eis.mul (Eis.pow x m) x).a + (Eis.mul (Eis.pow y m) y).a) = mid.a := by omega
      rw [this]; exact hm1
    · have : (Eis.mul (Eis.pow y m) y).b + mid.b + (Eis.mul (Eis.pow x m) x).b -
          ((Eis.mul (Eis.pow x m) x).b + (Eis.mul (Eis.pow y m) y).b) = mid.b := by omega
      rw [this]; exact hm2

theorem Eis.pow_scalar (c : Int) (n : Nat) : Eis.pow ⟨c, 0⟩ n = ⟨c ^ n, 0⟩ := by
  induction n with
  | zero => simp [Eis.pow, Eis.one]
  | succ n ih =>
    rw [Eis.pow, ih, Int.pow_succ]
    simp [Eis.mul]

theorem Eis.pow_mul_distrib (x y : Eis) (n : Nat) :
    Eis.pow (Eis.mul x y) n = Eis.mul (Eis.pow x n) (Eis.pow y n) := by
  induction n with
  | zero => simp [Eis.pow, Eis.mul_one]
  | succ n ih =>
    rw [Eis.pow, Eis.pow, Eis.pow, ih]
    rw [Eis.mul_assoc, ← Eis.mul_assoc (Eis.pow y n) x y, Eis.mul_comm (Eis.pow y n) x,
        Eis.mul_assoc, ← Eis.mul_assoc]

theorem Eis.one_pow (n : Nat) : Eis.pow Eis.one n = Eis.one := by
  induction n with
  | zero => rfl
  | succ j ih => rw [Eis.pow, ih, Eis.mul_one]

/-- Quadratic non-residuosity of `-3` modulo every prime `r ≡ 5 (mod 6)` via `Z[ω]`:
`(-3)^((r - 1) / 2) ≡ -1 (mod r)`. -/
theorem neg_three_euler_criterion {r : Nat} (hr : IsPrime r) (hr3 : r % 3 = 2) (hrodd : r % 2 = 1) :
    ZMod r ((-3 : Int) ^ ((r - 1) / 2)) (-1) := by
  let g : Eis := ⟨1, 2⟩
  let ω : Eis := ⟨0, 1⟩
  have hg_split : g = Eis.add Eis.one (Eis.mul ⟨2, 0⟩ ω) := by decide
  have hg_sq : Eis.pow g 2 = ⟨-3, 0⟩ := by decide
  have hω3 : Eis.pow ω 3 = Eis.one := by decide
  have hω2 : Eis.pow ω 2 = ⟨-1, -1⟩ := by decide
  have hωr : Eis.pow ω r = ⟨-1, -1⟩ := by
    have hr_eq : r = 3 * (r / 3) + 2 := by omega
    rw [hr_eq, Eis.pow_add, Eis.pow_mul, hω3, Eis.one_pow, Eis.one_mul, hω2]
  have hfresh := Eis.freshman_dream hr Eis.one (Eis.mul ⟨2, 0⟩ ω)
  rw [← hg_split, Eis.one_pow, Eis.pow_mul_distrib, Eis.pow_scalar, hωr] at hfresh
  have h2r : ZMod r ((2 : Int) ^ r) 2 := fermat_pow_nat hr 2
  have hgr_a : ZMod r (Eis.pow g r).a (-1) := by
    have h1 := hfresh.1
    simp only [Eis.add, Eis.one, Eis.mul] at h1
    have hsimp : (1 : Int) + ((2 : Int) ^ r * -1 - 0 * -1) = 1 - (2 : Int) ^ r := by grind
    rw [hsimp] at h1
    have hsub : ZMod r (1 - (2 : Int) ^ r) (-1) := by
      have := zmod_sub (zmod_refl r 1) h2r
      simpa using this
    exact zmod_trans h1 hsub
  have hgr_exact : (Eis.pow g r).a = (-3 : Int) ^ ((r - 1) / 2) := by
    have hr_odd : r = 2 * ((r - 1) / 2) + 1 := by omega
    rw [hr_odd, Eis.pow_add, Eis.pow_mul, hg_sq, Eis.pow_scalar]
    simp [Eis.pow, Eis.one, Eis.mul, g]
  rw [hgr_exact] at hgr_a
  exact hgr_a

/-! ### Part 5: Even Perfect Numbers Have No Superdivisor & Odd Numbers Always Have One -/

/-- **Main Theorem 2 (Even half of OEIS A254748 Conjecture 1)**:
Every even perfect number `n = 2^(q - 1) * (2^q - 1)` (where `q ≥ 2` and `2^q - 1` is prime)
has NO superdivisor. -/
theorem even_perfect_no_superdivisor (q : Nat) (hq2 : 2 ≤ q) (hMp : IsPrime (2 ^ q - 1)) :
    IsZeroSuperdivisor (2 ^ (q - 1) * (2 ^ q - 1)) := by
  intro k hs
  let M := 2 ^ q - 1
  let n := 2 ^ (q - 1) * M
  have h2q : 4 ≤ 2 ^ q := by
    have h1 : 2 ^ 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq2
    simpa using h1
  have h2qm1 : 2 ≤ 2 ^ (q - 1) := by
    have h1 : 2 ^ 1 ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using h1
  have hn4 : 4 ≤ n := by
    have hM3 : 3 ≤ M := by omega
    have : 2 * 3 ≤ 2 ^ (q - 1) * M := Nat.mul_le_mul h2qm1 hM3
    omega
  have hneven : n % 2 = 0 := by
    have h2dvd : 2 ∣ 2 ^ (q - 1) := by
      have : q - 1 = (q - 2) + 1 := by omega
      rw [this, Nat.pow_succ]
      exact ⟨2 ^ (q - 2), by omega⟩
    rcases h2dvd with ⟨t, ht⟩
    have : n = 2 * (t * M) := by simp only [n, ht]; grind
    omega
  have hstruct := superdivisor_even_implies_d_odd_ge3 hn4 hneven hs
  rcases hstruct with ⟨hd_odd, hd3, _, _⟩
  have hred := superdivisor_reduced (by omega : 1 ≤ n) hs
  rcases hred with ⟨_, hkd, hm1, _, _⟩
  let d := n / k
  have hd_dvd_n : d ∣ 2 ^ (q - 1) * M := ⟨k, by show n = d * k; rw [Nat.mul_comm]; exact hkd.symm⟩
  have hd_dvd_M : d ∣ M := by
    have hcop : Nat.gcd d (2 ^ (q - 1)) = 1 :=
      Classical.byContradiction fun hne => by
        have hpos : 0 < Nat.gcd d (2 ^ (q - 1)) := Nat.gcd_pos_of_pos_left _ (by omega)
        rcases exists_prime_dvd (by omega : 2 ≤ Nat.gcd d (2 ^ (q - 1))) with ⟨r, hr, hrg⟩
        have hrd : r ∣ d := Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _)
        have hr2p : r ∣ 2 ^ (q - 1) := Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _)
        have hr2 : r ∣ 2 := dvd_of_prime_dvd_pow hr hr2p
        have hle : r ≤ 2 := Nat.le_of_dvd (by omega) hr2
        have := hr.1
        have hr_eq2 : r = 2 := by omega
        rw [hr_eq2] at hrd
        rcases hrd with ⟨t, ht⟩
        omega
    exact dvd_of_coprime_dvd_mul hcop hd_dvd_n
  have hd_eq_M : n / k = M := by
    rcases hMp.2 d hd_dvd_M with h1 | h2
    · omega
    · exact h2
  have hk_eq : k = 2 ^ (q - 1) := by
    rw [hd_eq_M] at hkd
    have hMpos : 0 < M := by omega
    exact Nat.eq_of_mul_eq_mul_right hMpos (by simpa [n] using hkd)
  by_cases hq_eq2 : q = 2
  · subst hq_eq2
    have hd_3 : n / k = 3 := by simp [hd_eq_M, M]
    have hk_2 : k = 2 := by simp [hk_eq]
    rw [hd_3, hk_2] at hm1
    rcases hm1 with ⟨t, ht⟩
    have h8 : ((3 : Nat) : Int) ^ (3 - 1) - 1 = 8 := by decide
    have h3 : ((2 + 1 : Nat) : Int) = 3 := rfl
    rw [h8, h3] at ht
    omega
  · have hq3 : 3 ≤ q := by omega
    have hq_odd : q % 2 = 1 :=
      Classical.byContradiction fun hqe => by
        have h4pow : ∀ a : Nat, 3 ∣ (4 ^ a - 1) := by
          intro a
          induction a with
          | zero => exact ⟨0, rfl⟩
          | succ a iha =>
            rcases iha with ⟨t, ht⟩
            have h1 : 1 ≤ 4 ^ a := Nat.one_le_pow a 4 (by omega)
            refine ⟨4 * t + 1, ?_⟩
            have : 4 ^ (a + 1) = 4 * 4 ^ a := by rw [Nat.pow_succ]; omega
            omega
        have h2q_eq : 2 ^ q = 4 ^ (q / 2) := by
          have hq2a : q = 2 * (q / 2) := by omega
          conv => lhs; rw [hq2a, Nat.pow_mul]
        have h3M : 3 ∣ M := by
          simpa [M, h2q_eq] using h4pow (q / 2)
        rcases hMp.2 3 h3M with h1 | h3eq
        · omega
        · have h8 : 8 ≤ 2 ^ q := by
            have : 2 ^ 3 ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq3
            simpa using this
          omega
    let t := (q - 1) / 2
    have hqt : q - 1 = 2 * t := by omega
    have h4mod3 : ∀ s : Nat, 4 ^ s % 3 = 1 := by
      intro s
      induction s with
      | zero => rfl
      | succ s ihs => rw [Nat.pow_succ, Nat.mul_mod, ihs]
    have hm_mod3 : (k + 1) % 3 = 2 := by
      have hk4 : k = 4 ^ t := by rw [hk_eq, hqt, Nat.pow_mul]
      rw [hk4, Nat.add_mod, h4mod3 t]
    rcases exists_prime_dvd_mod3_eq2 hm_mod3 with ⟨r, hr, hrm, hr3⟩
    have hr_odd : r % 2 = 1 :=
      Classical.byContradiction fun hre => by
        have hr2 : r = 2 := by
          have : 2 ∣ r := ⟨r / 2, by omega⟩
          rcases hr.2 2 this with h1 | h2
          · omega
          · exact h2.symm
        subst hr2
        have hkev : k % 2 = 0 := by
          rw [hk_eq]
          have : q - 1 = (q - 2) + 1 := by omega
          rw [this, Nat.pow_succ]
          omega
        rcases hrm with ⟨u, hu⟩
        omega
    have hr5 : 5 ≤ r := by have := hr.1; omega
    -- Step A: (2^t)^2 ≡ -1 (mod r) ⇒ (r - 1) / 2 is EVEN!
    have hsq_neg1 : ZMod r (((2 ^ t : Nat) : Int) ^ 2) (-1) := by
      have hk_sq : k = (2 ^ t) ^ 2 := by rw [hk_eq, hqt, Nat.mul_comm, Nat.pow_mul]
      rcases hrm with ⟨u, hu⟩
      refine ⟨(u : Int), ?_⟩
      have hcast : (((2 ^ t) ^ 2 : Nat) : Int) = ((2 ^ t : Nat) : Int) ^ 2 := cast_pow (2 ^ t) 2
      have h1 : ((2 ^ t : Nat) : Int) ^ 2 + 1 = ((k + 1 : Nat) : Int) := by
        rw [← hcast, ← hk_sq]; omega
      have h2 : ((k + 1 : Nat) : Int) = (r : Int) * (u : Int) := by
        have := congrArg (fun x : Nat => (x : Int)) hu; simpa [cast_mul] using this
      omega
    have hr_n2t : ¬ r ∣ 2 ^ t := by
      intro hdiv
      rcases hdiv with ⟨u, hu⟩
      have h1 : (r : Int) ∣ ((2 ^ t : Nat) : Int) ^ 2 := by
        have hti : ((2 ^ t : Nat) : Int) = (r : Int) * (u : Int) := by
          have := congrArg (fun x : Nat => (x : Int)) hu; simpa [cast_mul] using this
        exact ⟨(r : Int) * (u : Int) ^ 2, by rw [hti]; grind⟩
      rcases h1 with ⟨v, hv⟩
      rcases hsq_neg1 with ⟨w, hw⟩
      have hr1 : r ∣ 1 := Int.ofNat_dvd.mp ⟨w - v, by grind⟩
      have : r ≤ 1 := Nat.le_of_dvd (by omega) hr1
      omega
    have hr_mod4 : (r - 1) / 2 % 2 = 0 :=
      Classical.byContradiction fun hodd_h => by
        have hh : (r - 1) / 2 % 2 = 1 := by omega
        have hL : ZMod r (((2 ^ t : Nat) : Int) ^ (r - 1)) 1 := fermat_little hr hr_n2t
        have hR : ZMod r (((2 ^ t : Nat) : Int) ^ (r - 1)) (-1) := by
          have hr1 : r - 1 = 2 * ((r - 1) / 2) := by omega
          rw [hr1, Int.pow_mul]
          have hp := zmod_pow hsq_neg1 ((r - 1) / 2)
          rw [int_neg_one_pow_odd _ hh] at hp
          exact hp
        have h1neg1 := zmod_trans (zmod_symm hL) hR
        rcases h1neg1 with ⟨w, hw⟩
        have hr2 : r ∣ 2 := Int.ofNat_dvd.mp ⟨w, by omega⟩
        have : r ≤ 2 := Nat.le_of_dvd (by omega) hr2
        omega
    -- Step B: d ≡ -3 (mod r) ⇒ d^((r-1)/2) ≡ -1 (mod r), contradicting d^(d-1) ≡ 1 (mod r)
    have hd_neg3 : ZMod r (d : Int) (-3) := by
      have hd2k : d + 3 = 2 * (k + 1) := by
        have h2q_eq : 2 ^ q = 2 * 2 ^ (q - 1) := by
          have : q = (q - 1) + 1 := by omega
          conv => lhs; rw [this, Nat.pow_succ]
          omega
        omega
      rcases hrm with ⟨u, hu⟩
      refine ⟨2 * (u : Int), ?_⟩
      have h1 : (d : Int) + 3 = 2 * ((k + 1 : Nat) : Int) := by
        have := congrArg (fun x : Nat => (x : Int)) hd2k; simpa [cast_add, cast_mul] using this
      have h2 : ((k + 1 : Nat) : Int) = (r : Int) * (u : Int) := by
        have := congrArg (fun x : Nat => (x : Int)) hu; simpa [cast_mul] using this
      grind
    let h := (r - 1) / 2
    have hdh_neg1 : ZMod r ((d : Int) ^ h) (-1) :=
      zmod_trans (zmod_pow hd_neg3 h) (neg_three_euler_criterion hr hr3 hr_odd)
    have hdd1 : ZMod r ((d : Int) ^ (d - 1)) 1 := zmod_of_dvd_mod hrm hm1
    let u := h / 2
    let v := 2 ^ (q - 1) - 1
    have h_eq : h = 2 * u := by omega
    have hd1_eq : d - 1 = 2 * v := by
      have h2q_eq : 2 ^ q = 2 * 2 ^ (q - 1) := by
        have : q = (q - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ]
        omega
      omega
    have hv_odd : v % 2 = 1 := by
      have : 2 ^ (q - 1) % 2 = 0 := by
        have : q - 1 = (q - 2) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      omega
    have hway1 : ZMod r ((d : Int) ^ (2 * u * v)) 1 := by
      have hexp : 2 * u * v = (d - 1) * u := by rw [hd1_eq]; grind
      rw [hexp, Int.pow_mul]
      have hp := zmod_pow hdd1 u
      rw [int_one_pow] at hp
      exact hp
    have hway2 : ZMod r ((d : Int) ^ (2 * u * v)) (-1) := by
      have hexp : 2 * u * v = h * v := by rw [h_eq]
      rw [hexp, Int.pow_mul]
      have hp := zmod_pow hdh_neg1 v
      rw [int_neg_one_pow_odd v hv_odd] at hp
      exact hp
    have h1neg1 := zmod_trans (zmod_symm hway1) hway2
    rcases h1neg1 with ⟨w, hw⟩
    have hr2 : r ∣ 2 := Int.ofNat_dvd.mp ⟨w, by omega⟩
    have : r ≤ 2 := Nat.le_of_dvd (by omega) hr2
    omega

/-- **Main Theorem 3**: Every odd positive integer `n` has `k = 1` as a superdivisor.
Together with `even_perfect_no_superdivisor`, OEIS A254748 Conjecture 1 ("every perfect number
has no superdivisor") holds if and only if there are no odd perfect numbers. -/
theorem odd_has_superdivisor (n : Nat) (hodd : n % 2 = 1) : IsSuperdivisor n 1 := by
  have hn1 : 1 ≤ n := by omega
  have hmain : (n + n) ∣ (n ^ n + n) := by
    have h2 : n + n = n * 2 := by omega
    rw [h2]
    have hfac : n ^ n + n = n * (n ^ (n - 1) + 1) := by
      have hpow : n ^ n = n ^ (n - 1) * n := nat_pow_pred_mul n n hn1
      rw [hpow]; grind
    rw [hfac]
    have hpow_odd : n ^ (n - 1) % 2 = 1 := by
      induction (n - 1) with
      | zero => rfl
      | succ j ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hodd]
    have h2dvd : 2 ∣ (n ^ (n - 1) + 1) := ⟨(n ^ (n - 1) + 1) / 2, by omega⟩
    rcases h2dvd with ⟨t, ht⟩
    exact ⟨t, by rw [ht]; grind⟩
  refine ⟨Nat.le_refl 1, Nat.one_dvd n, ?_, ?_, ?_⟩ <;>
  · change (n / 1 + n) ∣ _
    rw [Nat.div_one]
    exact hmain

#print axioms prime_succ_no_superdivisor
#print axioms twin_prime_avg_no_superdivisor
#print axioms even_perfect_no_superdivisor
#print axioms odd_has_superdivisor

end Superdivisor
