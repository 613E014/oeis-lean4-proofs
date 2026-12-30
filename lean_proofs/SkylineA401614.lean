import Std

/-!
# Skyline visibility and a lower bound for A401614

Positions are numbered from zero. Each ordered interval [i,j] counts an
undirected edge only once, from its smaller endpoint to its larger endpoint.
-/
namespace Skyline

abbrev Heights := Nat → Nat
variable {h : Heights} {i k j n : Nat}

def slope (h : Heights) (i j : Nat) : Rat :=
  ((h j : Rat) - h i) / ((j : Rat) - i)

def Visible (h : Heights) (i j : Nat) : Prop :=
  ∀ k, i < k → k < j → slope h i k ≤ slope h i j

private theorem pos {a b : Nat} (h : a < b) : 0 < (b : Rat) - a :=
  (Rat.lt_iff_sub_pos _ _).mp (Rat.natCast_lt_natCast.mpr h)

private theorem cross {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a*d ≤ c*b := by
  have e : a/b*d = (a*d)/b := by simp only [Rat.div_def]; grind
  rw [← Rat.not_lt, Rat.div_lt_iff hd, e, Rat.lt_div_iff hb, Rat.not_lt]

private theorem left_right (h : Heights) (a : i < k) (b : k < j) :
    slope h i k ≤ slope h i j ↔ slope h i j ≤ slope h k j := by
  unfold slope
  rw [cross (pos a) (pos (Nat.lt_trans a b)), cross (pos (Nat.lt_trans a b)) (pos b)]
  grind

private theorem left_mid (h : Heights) (a : i < k) (b : k < j) :
    slope h i k ≤ slope h i j ↔ slope h i k ≤ slope h k j := by
  unfold slope
  rw [cross (pos a) (pos (Nat.lt_trans a b)), cross (pos a) (pos b)]
  grind

theorem visible_line (h : Heights) (i j : Nat) :
    Visible h i j ↔ ∀ k, i < k → k < j →
      (j-i) * h k ≤ (j-k) * h i + (k-i) * h j := by
  unfold Visible
  have eq (k) (a : i < k) (b : k < j) :
      slope h i k ≤ slope h i j ↔ (j-i) * h k ≤ (j-k) * h i + (k-i) * h j := by
    unfold slope
    rw [cross (pos a) (pos (Nat.lt_trans a b)), ← Rat.natCast_le_natCast]
    have sub {x y : Nat} (p : x < y) : ((y-x : Nat) : Rat) = (y : Rat) - x := by
      have e := congrArg (fun t : Nat => (t : Rat)) (Nat.sub_add_cancel (Nat.le_of_lt p))
      rw [Rat.natCast_add] at e
      grind
    rw [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul,
        sub a, sub b, sub (Nat.lt_trans a b)]
    grind
  exact ⟨fun v k a b => (eq k a b).mp (v k a b), fun v k a b => (eq k a b).mpr (v k a b)⟩

private theorem mid_left (h : Heights) (a : i < k) (b : k < j) :
    slope h i j ≤ slope h i k ↔ slope h k j ≤ slope h i k := by
  unfold slope
  rw [cross (pos (Nat.lt_trans a b)) (pos a), cross (pos b) (pos a)]
  grind

private theorem right_left (h : Heights) (a : i < k) (b : k < j) :
    slope h k j ≤ slope h i j ↔ slope h i j ≤ slope h i k := by
  unfold slope
  rw [cross (pos b) (pos (Nat.lt_trans a b)), cross (pos (Nat.lt_trans a b)) (pos a)]
  grind

private theorem sign (h : Heights) (a : i < j) :
    (0 < slope h i j ↔ h i < h j) ∧ (slope h i j < 0 ↔ h j < h i) := by
  unfold slope
  rw [Rat.lt_div_iff (pos a), Rat.div_lt_iff (pos a), Rat.zero_mul]
  constructor
  · rw [← Rat.lt_iff_sub_pos, Rat.natCast_lt_natCast]
  · rw [Rat.sub_lt_iff, Rat.zero_add, Rat.natCast_lt_natCast]

private theorem argMax (f : Nat → Rat) {a b : Nat} (p : a ≤ b) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ (∀ x, a ≤ x → x ≤ b → f x ≤ f k) ∧
      (∀ x, k < x → x ≤ b → f x < f k) := by
  induction b with
  | zero =>
    refine ⟨0, p, Nat.le_refl _, ?_, ?_⟩
    · intro x _ xl
      rw [show x = 0 by omega]
      exact Rat.le_refl
    · intro x xg xl; omega
  | succ b ih =>
    by_cases e : a = b+1
    · refine ⟨a, Nat.le_refl _, p, ?_, ?_⟩
      · intro x xg xl
        rw [show x = a by omega]
        exact Rat.le_refl
      · intro x xg xl; omega
    obtain ⟨k, ka, kb, u, v⟩ := ih (by omega)
    by_cases l : f k ≤ f (b+1)
    · refine ⟨b+1, p, Nat.le_refl _, ?_, ?_⟩
      · intro x xg xl
        by_cases r : x = b+1
        · rw [r]; exact Rat.le_refl
        exact Rat.le_trans (u x xg (by omega)) l
      · intro x xg xl; omega
    · refine ⟨k, ka, by omega, ?_, ?_⟩
      · intro x xg xl
        by_cases r : x = b+1
        · rw [r]; exact Rat.le_of_lt (Rat.not_le.mp l)
        exact u x xg (by omega)
      · intro x xg xl
        by_cases r : x = b+1
        · rw [r]; exact Rat.not_le.mp l
        exact v x xg (by omega)

private theorem argMin (f : Nat → Rat) {a b : Nat} (p : a ≤ b) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ (∀ x, a ≤ x → x ≤ b → f k ≤ f x) ∧
      (∀ x, x < k → a ≤ x → f k < f x) := by
  obtain ⟨r, ra, rb, u, v⟩ := argMax (fun i => -f (a+b-i)) p
  refine ⟨a+b-r, by omega, by omega, ?_, ?_⟩
  · intro x xg xl
    have e := Rat.neg_le_neg_iff.mp (u (a+b-x) (by omega) (by omega))
    rwa [show a+b-(a+b-x) = x by omega] at e
  · intro x xg xl
    have e := Rat.neg_lt_neg_iff.mp (v (a+b-x) (by omega) (by omega))
    rwa [show a+b-(a+b-x) = x by omega] at e

/-- A strict supporting vertex separates the two visibility graphs. -/
private def Cut (h : Heights) (i k j : Nat) : Prop :=
  ∀ x y, i ≤ x → x < k → k < y → y ≤ j → ¬ Visible h x y

private theorem split_chord (v : Visible h i j) (d : i+1 < j) :
    ∃ k, i < k ∧ k < j ∧ Visible h i k ∧ Visible h k j := by
  obtain ⟨k, a, b, u, _⟩ := argMax (slope h i) (by omega : i+1 ≤ j-1)
  refine ⟨k, a, by omega, fun z p q => u z p (by omega), ?_⟩
  intro z p q
  have s := (mid_left h a p).mp (u z (by omega) (by omega))
  have t := (left_mid h a (by omega : k < j)).mp (v k a (by omega))
  exact Rat.le_trans s t

private theorem cut_peak
    (lt : ∀ x, i ≤ x → x < k → h x < h k)
    (le : ∀ y, k < y → y ≤ j → h y ≤ h k) : Cut h i k j := by
  intro x y xi xk ky yj v
  have s := (sign h xk).1.mpr (lt x xi xk)
  have t := Rat.le_trans (Rat.le_of_lt s) ((left_mid h xk ky).mp (v k xk ky))
  have l : 0 < slope h k y := by
    rw [Rat.lt_iff_le_and_not_ge]
    exact ⟨t, fun r => (Rat.not_le.mpr s)
      (Rat.le_trans ((left_mid h xk ky).mp (v k xk ky)) r)⟩
  exact Nat.not_lt.mpr (le y ky yj) ((sign h ky).1.mp l)

private theorem cut_right (d : i < j) (nv : ¬ Visible h i j)
    (peak : ∀ x, i ≤ x → x ≤ j → h x ≤ h j) :
    ∃ k, i < k ∧ k < j ∧ Visible h i k ∧ Cut h i k j ∧ h i < h k := by
  obtain ⟨k, a, b, u, w⟩ := argMax (slope h i) (show i+1 ≤ j from d)
  have lt : k < j := by
    by_cases e : k = j
    · subst k; exact False.elim (nv (fun x p q => u x p (by omega)))
    omega
  refine ⟨k, a, lt, fun z p q => u z p (by omega), ?_, ?_⟩
  · intro x y xi xk ky yj v
    have s : slope h i k ≤ slope h x k := by
      by_cases e : i = x
      · rw [e]; exact Rat.le_refl
      exact (left_right h (by omega : i < x) xk).mp (u x (by omega) (by omega))
    have t := Rat.le_trans s ((left_mid h xk ky).mp (v k xk ky))
    exact Rat.not_le.mpr (w y ky yj) ((left_mid h a ky).mpr t)
  · have l : 0 ≤ slope h i j :=
      Rat.not_lt.mp (fun t => Nat.not_lt.mpr (peak i (by omega) (by omega)) ((sign h d).2.mp t))
    exact (sign h a).1.mp (Rat.not_le.mp
      (fun s => Rat.not_le.mpr (w j lt (by omega)) (Rat.le_trans s l)))

private theorem cut_left (d : i < j) (nv : ¬ Visible h i j)
    (peak : ∀ x, i ≤ x → x ≤ j → h x ≤ h i) :
    ∃ k, i < k ∧ k < j ∧ Visible h k j ∧ Cut h i k j ∧ h j < h k := by
  obtain ⟨k, a, b, u, w⟩ :=
    argMin (fun x => slope h x j) (by omega : i ≤ j-1)
  have q : k < j := by omega
  have lt : i < k := by
    by_cases e : k = i
    · subst k; exact False.elim (nv (fun x p r =>
        (left_right h p r).mpr (u x (by omega) (by omega))))
    omega
  refine ⟨k, lt, q, fun z p r => (left_right h p r).mpr (u z (by omega) (by omega)), ?_, ?_⟩
  · intro x y xi xk ky yj v
    have s : slope h k y ≤ slope h k j := by
      by_cases e : j = y
      · rw [e]; exact Rat.le_refl
      exact (left_right h ky (by omega : y < j)).mpr (u y (by omega) (by omega))
    have t := Rat.le_trans ((left_mid h xk ky).mp (v k xk ky)) s
    exact Rat.not_le.mpr (w x xk xi) ((left_right h xk q).mp ((left_mid h xk q).mpr t))
  · have l : slope h i j ≤ 0 :=
      Rat.not_lt.mp (fun t => Nat.not_lt.mpr (peak j (by omega) (by omega)) ((sign h d).1.mp t))
    exact (sign h q).2.mp (Rat.not_le.mp
      (fun s => Rat.not_le.mpr (w i lt (by omega)) (Rat.le_trans l s)))

/-! ## Finite sums and exact graph counts -/

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => total f t + f t

def seg (f : Nat → Nat) (a b : Nat) := total f b - total f a

private theorem total_mono (f : Nat → Nat) (p : i ≤ j) :
    total f i ≤ total f j := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    by_cases r : i = j+1
    · rw [r]; exact Nat.le_refl _
    · rw [total]; have := ih (by omega); omega

private theorem divide (f : Nat → Nat) (a : i ≤ k) (b : k ≤ j) :
    seg f i j = seg f i k + seg f k j := by
  have := total_mono f a
  have := total_mono f b
  unfold seg
  omega

private theorem unit (f : Nat → Nat) (i : Nat) : seg f i (i+1) = f i := by
  simp [seg, total]

private theorem empty (f : Nat → Nat) (i : Nat) : seg f i i = 0 := by
  simp [seg]

private theorem last (f : Nat → Nat) (a : i ≤ j) :
    seg f i (j+1) = seg f i j + f j := by
  rw [divide f a (Nat.le_succ j), unit]

private theorem seg_zero {f : Nat → Nat} (p : i ≤ j) (h : ∀ x, i ≤ x → x < j → f x = 0) :
    seg f i j = 0 := by
  induction j with
  | zero => rw [show i = 0 by omega, empty]
  | succ j ih =>
    by_cases r : i = j+1
    · rw [r, empty]
    · rw [last f (by omega), h j (by omega) (by omega),
        ih (by omega) (fun x u v => h x u (by omega))]

private theorem seg_ge (f : Nat → Nat) {x : Nat} (p : i ≤ x) (q : x < j) :
    f x ≤ seg f i j := by
  rw [divide f p (by omega : x ≤ j), divide f (Nat.le_succ x) q, unit]
  omega

private theorem seg_plus {f g r : Nat → Nat} (p : i ≤ j)
    (h : ∀ x, i ≤ x → x < j → f x = g x + r x) :
    seg f i j = seg g i j + seg r i j := by
  induction j with
  | zero => simp only [show i = 0 by omega, empty, Nat.add_zero]
  | succ j ih =>
    by_cases e : i = j+1
    · simp only [e, empty, Nat.add_zero]
    rw [last f (by omega), last g (by omega), last r (by omega),
      ih (by omega) (fun x u v => h x u (by omega)), h j (by omega) (by omega)]
    omega

private theorem swap (f : Nat → Nat → Nat) (a b : Nat) (p : a ≤ b) (q : i ≤ j) :
    seg (fun y => seg (fun x => f x y) a b) i j = seg (fun x => seg (f x) i j) a b := by
  induction j with
  | zero =>
    rw [show i = 0 by omega, empty, seg_zero p (fun _ _ _ => empty _ _)]
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e, empty, seg_zero p (fun _ _ _ => empty _ _)]
    rw [last _ (by omega), ih (by omega)]
    exact (seg_plus p (fun x _ _ => last (f x) (by omega : i ≤ j))).symm

open Classical in
noncomputable def edge (h : Heights) (x y : Nat) : Nat :=
  if x < y ∧ Visible h x y then 1 else 0

noncomputable def L (h : Heights) (i j : Nat) := seg (fun y => edge h i (y+1)) i j
noncomputable def R (h : Heights) (i j : Nat) := seg (fun x => edge h x j) i j
noncomputable def box (h : Heights) (i j a b : Nat) :=
  seg (fun x => seg (fun y => edge h x (y+1)) a b) i j
noncomputable def E (h : Heights) (i j : Nat) := box h i j i j

/-- Heights solve the visibility equations on n+1 points, numbered 0 through n. -/
def Valid (h : Heights) (n : Nat) : Prop :=
  ∀ x, x ≤ n → h x = R h 0 x + L h x n

private def Local (h : Heights) (i j : Nat) : Prop :=
  ∀ x, i < x → x < j → h x = R h i x + L h x j

private theorem edge_zero (h : Heights) (p : j ≤ i) : edge h i j = 0 := by
  simp [edge, Nat.not_lt.mpr p]

private theorem edge_yes (p : i < j) (v : Visible h i j) : edge h i j = 1 := by
  simp [edge, p, v]

private theorem adjacent (h : Heights) (i : Nat) : edge h i (i+1) = 1 :=
  edge_yes (Nat.lt_succ_self _) (by intro _ _ _; omega)

private theorem vert (h : Heights) {a b : Nat} (p : i ≤ k) (q : k ≤ j) :
    box h i j a b = box h i k a b + box h k j a b :=
  divide _ p q

private theorem horiz (h : Heights) {a b : Nat} (l : a ≤ b) (p : i ≤ k) (q : k ≤ j) :
    box h a b i j = box h a b i k + box h a b k j :=
  seg_plus l (fun _ _ _ => divide _ p q)

private theorem below (h : Heights) {a b : Nat} (p : i ≤ j) (q : a ≤ b) (l : b ≤ i) :
    box h i j a b = 0 :=
  seg_zero p (fun _ _ _ => seg_zero q (fun _ _ _ => edge_zero h (by omega)))

private theorem decomp (h : Heights) (p : i ≤ k) (q : k ≤ j) :
    E h i j = E h i k + E h k j + box h i k k j := by
  unfold E
  rw [vert h p q, horiz h p p q, horiz h q p q, below h q p (Nat.le_refl _)]
  omega

private theorem hand (h : Heights) (n : Nat) :
    seg (fun x => R h 0 x) 0 (n+1) = E h 0 n ∧
      seg (fun x => L h x n) 0 (n+1) = E h 0 n := by
  have a : seg (fun x => L h x n) 0 n = E h 0 n := by
    have e (x : Nat) (p : x < n) :
        seg (fun y => edge h x (y+1)) 0 n = L h x n + 0 := by
      rw [divide _ (Nat.zero_le x) (Nat.le_of_lt p), seg_zero (Nat.zero_le x)
          (fun _ _ _ => edge_zero h (by omega)), Nat.zero_add]
      rfl
    have s := seg_plus (Nat.zero_le n) (fun x _ q => e x q)
    rw [seg_zero (f := fun _ => 0) (Nat.zero_le n) (by intros; rfl), Nat.add_zero] at s
    exact s.symm
  refine ⟨?_, by rw [last _ (Nat.zero_le n), a, L, empty, Nat.add_zero]⟩
  have b : seg (fun x => R h 0 x) 0 (n+1) = seg (fun y => R h 0 (y+1)) 0 n := by
    clear a
    induction n with
    | zero => rw [unit, R, empty, empty]
    | succ t ih =>
      rw [last _ (Nat.zero_le (t+1)), last (fun y => R h 0 (y+1)) (Nat.zero_le t),
          ih]
  rw [b]
  have e (y : Nat) (p : y < n) :
      seg (fun x => edge h x (y+1)) 0 n = R h 0 (y+1) + 0 := by
    rw [divide _ (Nat.zero_le (y+1)) p,
      seg_zero p (fun _ _ _ => edge_zero h (by omega))]
    rfl
  have s := seg_plus (Nat.zero_le n) (fun y _ q => e y q)
  rw [seg_zero (f := fun _ => 0) (Nat.zero_le n) (by intros; rfl), Nat.add_zero] at s
  rw [← s, swap (fun x y => edge h x (y+1)) 0 n (Nat.zero_le _) (Nat.zero_le _)]
  rfl

theorem handshake (v : Valid h n) : total h (n+1) = 2 * E h 0 n := by
  have s := seg_plus (Nat.zero_le (n+1)) (fun x _ q => v x (by omega))
  rw [(hand h n).1, (hand h n).2] at s
  simpa [seg, total, Nat.two_mul] using s

private theorem local_cut (lc : Local h i j) (a : i < k) (b : k < j)
    (c : Cut h i k j) :
    Local h i k ∧ Local h k j ∧ L h i j = L h i k ∧ R h i j = R h k j ∧
      E h i j = E h i k + E h k j := by
  have z (x y : Nat) (xi : i ≤ x) (xk : x < k) (ky : k < y) (yj : y ≤ j) :
      edge h x y = 0 := by simp [edge, c x y xi xk ky yj]
  have left (x : Nat) (xi : i ≤ x) (xk : x < k) : L h x j = L h x k := by
    unfold L
    rw [divide _ (by omega : x ≤ k) (by omega : k ≤ j),
        seg_zero (by omega : k ≤ j) (fun y _ _ => z x (y+1) xi xk (by omega) (by omega)), Nat.add_zero]
  have right (y : Nat) (ky : k < y) (yj : y ≤ j) : R h i y = R h k y := by
    unfold R
    rw [divide _ (by omega : i ≤ k) (by omega : k ≤ y),
        seg_zero (by omega : i ≤ k) (fun x xi xk => z x y xi xk ky yj), Nat.zero_add]
  refine ⟨?_, ?_, left i (by omega) a, right j b (by omega), ?_⟩
  · intro x xi xk; rw [lc x xi (by omega), left x (by omega) xk]
  · intro y ky yj; rw [lc y (by omega) yj, right y ky (by omega)]
  · have e : box h i k k j = 0 := seg_zero (by omega : i ≤ k)
      (fun x xi xk => seg_zero (by omega : k ≤ j)
        (fun y _ _ => z x (y+1) xi xk (by omega) (by omega)))
    rw [decomp h (by omega : i ≤ k) (by omega : k ≤ j), e, Nat.add_zero]

private theorem box_one (h : Heights) (x y : Nat) :
    box h x (x+1) y (y+1) = edge h x (y+1) := by
  rw [box, unit, unit]

private theorem box_ge (h : Heights) (a : i < k) (b : k < j) :
    edge h i j ≤ box h i k k j := by
  have e : edge h i (j-1+1) ≤ box h i k k j :=
    Nat.le_trans (seg_ge (fun y => edge h i (y+1)) (by omega : k ≤ j-1) (by omega : j-1 < j))
      (seg_ge (fun x => seg (fun y => edge h x (y+1)) k j) (Nat.le_refl i) a)
  rwa [show j-1+1=j by omega] at e

/-- A visible chord spanning d unit gaps has at least 2d−1 edges below it,
including the chord and the adjacent pairs. -/
theorem chord_edges {i j : Nat} (a : i < j) (v : Visible h i j) :
    2*(j-i) ≤ E h i j + 1 := by
  by_cases p : j = i+1
  · subst j
    rw [E, box_one, adjacent]
    omega
  obtain ⟨k, l, r, u, w⟩ := split_chord v (by omega)
  have le := chord_edges l u
  have re := chord_edges r w
  have b := box_ge h l r
  rw [edge_yes a v] at b
  rw [decomp h (by omega : i ≤ k) (by omega : k ≤ j)]
  omega
termination_by j-i

private theorem graph_path (h : Heights) (p : i ≤ j) : j-i ≤ E h i j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j+1
    · omega
    have := ih (by omega)
    rw [decomp h (by omega : i ≤ j) (Nat.le_succ j)]
    have one : E h j (j+1) = 1 := by rw [E, box_one, adjacent]
    rw [one]
    omega

/-- All interior adjacent pairs are disjoint from the edges meeting either
endpoint. Only the outer chord can be counted twice at the two ends. -/
theorem endpoint_degrees (h : Heights) (a : i < j) :
    L h i j + R h i j + (j-i) ≤ E h i j + 3 := by
  by_cases e : j = i+1
  · subst j
    rw [L, R, unit, unit, adjacent]
    omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have eq : E h i (m+1) = L h i (m+1) + (E h (i+1) m + R h (i+1) (m+1)) := by
    unfold E
    rw [vert h (Nat.le_succ i) (by omega : i+1 ≤ m+1), box, unit]
    change L h i (m+1) + box h (i+1) (m+1) i (m+1) = _
    rw [horiz h (by omega : i+1 ≤ m+1) (Nat.le_succ i) (by omega : i+1 ≤ m+1),
      below h (by omega : i+1 ≤ m+1) (Nat.le_succ i) (Nat.le_refl _), Nat.zero_add]
    rw [horiz h (by omega : i+1 ≤ m+1) (by omega : i+1 ≤ m) (Nat.le_succ m)]
    rw [vert h (by omega : i+1 ≤ m) (Nat.le_succ m),
      below h (Nat.le_succ m) (by omega : i+1 ≤ m) (Nat.le_refl _), Nat.add_zero]
    have f : box h (i+1) (m+1) m (m+1) = R h (i+1) (m+1) := by simp only [box, unit, R]
    simp only [f, Nat.add_zero]
  have f : R h i (m+1) = edge h i (m+1) + R h (i+1) (m+1) := by
    rw [R, divide _ (Nat.le_succ i) (by omega : i+1 ≤ m+1), unit]
    rfl
  have le : edge h i (m+1) ≤ 1 := by unfold edge; split <;> omega
  have := graph_path h (by omega : i+1 ≤ m)
  rw [eq, f]
  change L h i (m+1) + (edge h i (m+1) + R h (i+1) (m+1)) + (m+1-i) ≤ _
  omega

/-! ## Charging the vertices of the upper hull

At a visible chord of length d, charge q for its possible one-edge
deficit from 2d. The endpoint-degree estimate costs three more units.
The remaining charge above height a is bounded by half of pot q a.
This avoids constructing any list of hull vertices.
-/
private def pot (q a : Nat) := (q+3-a)*(q+2-a)

private theorem pot_anti (q : Nat) {a b : Nat} (p : a ≤ b) : pot q b ≤ pot q a :=
  Nat.mul_le_mul (by omega : q+3-b ≤ q+3-a) (by omega : q+2-b ≤ q+2-a)

private theorem charge (q : Nat) {a b : Nat} (p : a < b) :
    2*(q+3) + pot q b ≤ 2*b + pot q a := by
  by_cases l : b ≤ q+2
  · have k := pot_anti q (by omega : a ≤ b-1)
    have e : pot q (b-1) = pot q b + 2*(q+3-b) := by
      unfold pot
      rw [show q+3-(b-1)=q+3-b+1 by omega, show q+2-(b-1)=q+3-b by omega,
        show q+3-b=q+2-b+1 by omega]
      grind
    omega
  · have := pot_anti q (Nat.le_of_lt p)
    omega

private theorem cap (q a : Nat) : q+2 ≤ a + pot q a := by
  by_cases l : a ≤ q+2
  · have := Nat.mul_le_mul_right (q+2-a) (by omega : 1 ≤ q+3-a)
    rw [Nat.one_mul] at this
    unfold pot
    omega
  · omega

private noncomputable def cost (q : Nat) (h : Heights) (i j : Nat) :=
  4*q*(j-i) + 2*(j-i) + 2*L h i j + 2*R h i j

private theorem charge_chord (q : Nat) (a : i < j) (v : Visible h i j) :
    cost q h i j ≤ (2*q+2)*E h i j + 2*(q+3) := by
  have p := Nat.mul_le_mul_left (2*q) (chord_edges a v)
  have u := endpoint_degrees h a
  unfold cost
  grind

private theorem cost_cut (q : Nat) (lc : Local h i j) (a : i < k) (b : k < j)
    (c : Cut h i k j) :
    cost q h i j + 2*h k = cost q h i k + cost q h k j := by
  obtain ⟨_, _, l, r, _⟩ := local_cut lc a b c
  unfold cost
  rw [l, r, lc k a b, show j-i=(k-i)+(j-k) by omega, Nat.mul_add]
  omega

/-- On a slope leading to a highest vertex, the exposed vertices have strictly
increasing heights, possibly followed by one horizontal chord at the top. -/
private theorem side (q : Nat) {i j : Nat} (a : i < j) (lc : Local h i j)
    (pk : (∀ x, i ≤ x → x ≤ j → h x ≤ h i) ∨ (∀ x, i ≤ x → x ≤ j → h x ≤ h j)) :
    cost q h i j + pot q (max (h i) (h j)) ≤
      (2*q+2)*E h i j + 2*(q+3) + pot q (min (h i) (h j)) := by
  by_cases v : Visible h i j
  · exact Nat.add_le_add (charge_chord q a v) (pot_anti q (by omega))
  rcases pk with p|p
  · obtain ⟨k, l, r, vis, c, gt⟩ := cut_left a v p
    obtain ⟨left, _, _, _, e⟩ := local_cut lc l r c
    have ih := side q l left (.inl (fun x u w => p x u (by omega)))
    have u := charge_chord q r vis
    have w := charge q gt
    have t := cost_cut q lc l r c
    have b := p k (by omega) (by omega)
    rw [Nat.max_eq_left b, Nat.min_eq_right b] at ih
    rw [Nat.max_eq_left (by omega : h j ≤ h i), Nat.min_eq_right (by omega : h j ≤ h i),
      e, Nat.mul_add (2*q+2)]
    omega
  · obtain ⟨k, l, r, vis, c, gt⟩ := cut_right a v p
    obtain ⟨_, right, _, _, e⟩ := local_cut lc l r c
    have ih := side q r right (.inr (fun x u w => p x (by omega) w))
    have u := charge_chord q l vis
    have w := charge q gt
    have t := cost_cut q lc l r c
    have b := p k (by omega) (by omega)
    rw [Nat.max_eq_right b, Nat.min_eq_left b] at ih
    rw [Nat.max_eq_right (by omega : h i ≤ h j), Nat.min_eq_left (by omega : h i ≤ h j),
      e, Nat.mul_add (2*q+2)]
    omega
termination_by j-i

private theorem end_pos (v : Valid h n) (p : 0 < n) :
    1 ≤ h 0 ∧ 1 ≤ h n ∧ 2*h 0 + 2*h n ≤ 2*L h 0 n + 2*R h 0 n := by
  have l := v 0 (Nat.zero_le _)
  have r := v n (Nat.le_refl _)
  rw [R, empty, Nat.zero_add] at l
  rw [L, empty, Nat.add_zero] at r
  have u : edge h 0 (0+1) ≤ L h 0 n :=
    seg_ge (fun y => edge h 0 (y+1)) (Nat.le_refl 0) p
  have w : edge h (n-1) n ≤ R h 0 n :=
    seg_ge (fun x => edge h x n) (Nat.zero_le (n-1)) (by omega)
  rw [adjacent] at u
  have e : edge h (n-1) n = 1 := edge_yes (by omega) (by intro _ _ _; omega)
  omega

private theorem peak_exists (h : Heights) (n : Nat) :
    ∃ k, k ≤ n ∧ (∀ x, x ≤ n → h x ≤ h k) ∧ (∀ y, y < k → h y < h k) := by
  obtain ⟨k, _, b, u, t⟩ := argMin (fun i => -(h i : Rat)) (Nat.zero_le n)
  exact ⟨k, b, fun x l => Rat.natCast_le_natCast.mp (Rat.neg_le_neg_iff.mp (u x (Nat.zero_le _) l)),
    fun y p => Rat.natCast_lt_natCast.mp (Rat.neg_lt_neg_iff.mp (t y p (Nat.zero_le _)))⟩

private theorem both_sides (q : Nat) (v : Valid h n) (p : 0 < n) :
    cost q h 0 n ≤ (2*q+2)*E h 0 n + 2*(q+2)*(q+2) + 4 := by
  obtain ⟨k, b, u, t⟩ := peak_exists h n
  obtain ⟨x, y, _⟩ := end_pos v p
  have lc : Local h 0 n := fun z _ l => v z (by omega)
  have one : pot q 1 = (q+2)*(q+1) := by
    unfold pot
    rw [show q+3-1=q+2 by omega, show q+2-1=q+1 by omega]
  have w : 2*(q+2)*(q+2) + 4 = 2*pot q 1 + 2*q + 8 := by rw [one]; grind
  rw [Nat.add_assoc, w]
  by_cases e : k = 0 ∨ k = n
  · have pk : (∀ z, 0 ≤ z → z ≤ n → h z ≤ h 0) ∨ (∀ z, 0 ≤ z → z ≤ n → h z ≤ h n) := by
      rcases e with r|r <;> subst k
      · exact .inl (fun z _ l => u z l)
      · exact .inr (fun z _ l => u z l)
    have := side q p lc pk
    have := pot_anti q (by omega : 1 ≤ min (h 0) (h n))
    omega
  have l : 0 < k := by omega
  have r : k < n := by omega
  have c : Cut h 0 k n := cut_peak (fun z _ lt => t z lt) (fun z _ le => u z le)
  obtain ⟨left, right, _, _, eq⟩ := local_cut lc l r c
  have il := side q l left (.inr (fun z _ le => u z (by omega)))
  have ir := side q r right (.inl (fun z _ le => u z le))
  rw [Nat.max_eq_right (u 0 (by omega)), Nat.min_eq_left (u 0 (by omega))] at il
  rw [Nat.max_eq_left (u n (by omega)), Nat.min_eq_right (u n (by omega))] at ir
  have := cost_cut q lc l r c
  have := pot_anti q x
  have := pot_anti q y
  have := cap q (h k)
  rw [eq, Nat.mul_add (2*q+2)]
  omega

/-- A family of linear bounds, indexed by an arbitrary positive integer v.
Here N is the number of buildings. -/
theorem budget_bound {N v : Nat} (p : 0 < N) (vp : 0 < v) (ok : Valid h (N-1)) :
    4*v*N ≤ v*total h N + 2*v*v + 8*v + 2*N := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
  change Valid h n at ok
  by_cases z : n = 0
  · subst n; grind
  have u := both_sides q ok (by omega)
  unfold cost at u
  rw [Nat.sub_zero] at u
  have x := end_pos ok (by omega)
  rw [show n.succ=n+1 by rfl, handshake ok]
  grind

/-- A bound without an auxiliary parameter. Natural subtraction is truncated. -/
theorem budget_quadratic {N : Nat} (p : 0 < N) (ok : Valid h (N-1)) :
    (4*N-8-total h N)^2 ≤ 16*N+4 := by
  have e := handshake ok
  rw [Nat.sub_add_cancel p] at e
  let b := 4*N-8-total h N
  by_cases z : b ≤ 2
  · have := Nat.pow_le_pow_left z 2
    change b^2 ≤ _
    omega
  let v := b / 4
  have r : b = 4*v ∨ b = 4*v+2 := by unfold v b; omega
  have u := budget_bound p (by omega : 0 < v) ok
  have l : v*b ≤ 2*v*v + 2*N := by
    have k : 4*N = b + 8 + total h N := by unfold b at *; omega
    rw [Nat.mul_right_comm, k, Nat.add_mul, Nat.add_mul] at u
    grind
  change b^2 ≤ _
  rcases r with r|r <;> rw [r] at l ⊢ <;> grind

/-! ## Passing to the least budget -/

private theorem unit_seg {f : Nat → Nat} (a : i ≤ j)
    (e : ∀ x, i ≤ x → x < j → f x = 1) : seg f i j = j-i := by
  induction j with
  | zero => rw [show i = 0 by omega, empty]
  | succ j ih =>
    by_cases z : i = j+1
    · rw [z, empty]; omega
    rw [last f (by omega), e j (by omega) (by omega),
      ih (by omega) (fun x l r => e x l (by omega))]
    omega

/-- A completely flat skyline witnesses existence for every length. -/
theorem flat (n : Nat) : Valid (fun _ => n) n := by
  have all (x y : Nat) (p : x < y) : edge (fun _ => n) x y = 1 := by
    apply edge_yes p
    rw [visible_line]
    intro k l r
    rw [← Nat.add_mul, show y-k+(k-x)=y-x by omega]
    exact Nat.le_refl _
  intro x l
  unfold R L
  rw [unit_seg (Nat.zero_le x) (fun y _ r => all _ _ r),
    unit_seg l (fun y p _ => all _ _ (by omega))]
  dsimp
  omega

/-- For N = 0 the budget is zero. For N > 0 use exactly the positions 0,...,N−1. -/
def Realized (N s : Nat) : Prop :=
  ∃ f : Heights, (0 < N → Valid f (N-1)) ∧ total f N = s

private theorem least (P : Nat → Prop) (x : Nat) (p : P x) : ∃ s, P s ∧ ∀ y, P y → s ≤ y := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : ∃ z, z < x ∧ P z
    · obtain ⟨z, a, b⟩ := e
      exact ih z a b
    · exact ⟨x, p, fun y r => Nat.le_of_not_lt (fun t => e ⟨y, t, r⟩)⟩

private theorem exists_min (N : Nat) : ∃ s, Realized N s ∧ ∀ y, Realized N y → s ≤ y :=
  least (Realized N) _ ⟨fun _ => N-1, fun _ => flat _, rfl⟩

noncomputable def a (N : Nat) := Classical.choose (exists_min N)

theorem a_minimum (N : Nat) : Realized N (a N) ∧ ∀ y, Realized N y → a N ≤ y :=
  Classical.choose_spec (exists_min N)

theorem a_zero : a 0 = 0 := by
  obtain ⟨f, _, r⟩ := (a_minimum 0).1
  exact r.symm

theorem a_even (N : Nat) : a N % 2 = 0 := by
  obtain ⟨f, h, e⟩ := (a_minimum N).1
  cases N with
  | zero => rw [a_zero]
  | succ n =>
    have z : Valid f n := h (by omega)
    rw [← e, handshake z]
    omega

theorem a_linear (N v : Nat) (vp : 0 < v) :
    4*v*N ≤ v*a N + 2*v*v + 8*v + 2*N := by
  by_cases z : N = 0
  · rw [z, Nat.mul_zero]; exact Nat.zero_le _
  obtain ⟨f, h, e⟩ := (a_minimum N).1
  rw [← e]
  exact budget_bound (by omega) vp (h (by omega))

/-- The minimum is at least 4N − 8 − 2√(4N+1), in integer form. -/
theorem a_lower (N : Nat) : (4*N-8-a N)^2 ≤ 16*N+4 := by
  by_cases z : N = 0
  · rw [z, a_zero]; decide
  obtain ⟨f, h, e⟩ := (a_minimum N).1
  rw [← e]
  exact budget_quadratic (by omega) (h (by omega))


/-! ## A sufficient local condition for the conjectured one-step inequality -/

def TrimPrefix (h : Heights) (n : Nat) : Prop :=
  h 0 = 1 ∧ (h 1 = 2 ∨ (h 1 = 3 ∧ h 2 = 2 ∧ 2 ≤ h 3 ∧ 3 ≤ n))

def trim (h : Heights) (i : Nat) : Nat := if i = 0 then h 1 - 1 else h (i+1)

private theorem shift_seg (f g : Nat → Nat) (d : i ≤ j)
    (e : ∀ x, i ≤ x → x < j → f x = g (x+1)) :
    seg f i j = seg g (i+1) (j+1) := by
  induction j with
  | zero => rw [show i=0 by omega, empty, empty]
  | succ j ih =>
    by_cases b : i = j+1
    · rw [b, empty, empty]
    rw [last f (by omega), last g (by omega), e j (by omega) (by omega),
      ih (by omega) (fun x p q => e x p (by omega))]

private theorem trim_sees (p : i < j) (v : Visible (trim h) i j) :
    Visible h (i+1) (j+1) := by
  rw [visible_line] at *
  intro k l r
  cases k with
  | zero => omega
  | succ k =>
    have vi := v k (by omega) (by omega)
    have t : trim h i ≤ h (i+1) := by
      by_cases s : i = 0
      · subst i; change h 1 - 1 ≤ h 1; omega
      · rw [trim, ite_eq_right s]; exact Nat.le_refl _
    rw [show trim h k = h (k+1) by simp [trim, Nat.ne_of_gt (by omega : 0 < k)],
      show trim h j = h (j+1) by simp [trim, Nat.ne_of_gt (by omega : 0 < j)]] at vi
    simp only [Nat.succ_sub_succ_eq_sub]
    exact Nat.le_trans vi (Nat.add_le_add (Nat.mul_le_mul_left (j-k) t) (Nat.le_refl _))

private theorem trim_preserves (_p : i < j) (pi : 0 < i)
    (v : Visible h (i+1) (j+1)) : Visible (trim h) i j := by
  rw [visible_line] at *
  intro k l r
  have vi := v (k+1) (by omega) (by omega)
  simp only [Nat.succ_sub_succ_eq_sub] at vi
  simpa [trim, Nat.ne_of_gt pi, Nat.ne_of_gt (by omega : 0 < k),
    Nat.ne_of_gt (by omega : 0 < j)] using vi

private theorem no_more (h : Heights) (p : i ≤ k) (r : k < j) (q : j ≤ n)
    (s : L h i n = L h i k) : edge h i j = 0 := by
  have m : edge h i (j-1+1) ≤ seg (fun y => edge h i (y+1)) k n :=
    seg_ge (fun y => edge h i (y+1)) (by omega : k ≤ j-1) (by omega)
  rw [show j-1+1=j by omega] at m
  unfold L at s
  rw [divide _ p (by omega : k ≤ n)] at s
  omega

private theorem first_blocked (v : Valid h n) (e : h 0 = 1) (p : 1 < j) (q : j ≤ n) :
    edge h 0 j = 0 := by
  apply no_more h (by omega : 0 ≤ 1) p q
  have x := v 0 (by omega)
  rw [R, empty, Nat.zero_add] at x
  have one : L h 0 1 = 1 := by rw [L, unit, adjacent]
  omega

private theorem one_degree (v : Valid h n) (p : 1 ≤ n) :
    h 1 = 1 + L h 1 n := by
  rw [v 1 p, R, unit, adjacent]

private theorem short (h : Heights) (i : Nat) (q : 2*h (i+1) ≤ h i + h (i+2)) :
    Visible h i (i+2) := by
  rw [visible_line]
  intro k l r
  rw [show k = i+1 by omega, show i+2-i=2 by omega, show i+2-(i+1)=1 by omega,
    show i+1-i=1 by omega, Nat.one_mul, Nat.one_mul]
  exact q

private theorem trim_edges (v : Valid h n) (e : TrimPrefix h n) (p : i < j) (q : j+1 ≤ n) :
    edge (trim h) i j = edge h (i+1) (j+1) := by
  have eq : Visible (trim h) i j ↔ Visible h (i+1) (j+1) := by
    refine ⟨trim_sees p, ?_⟩
    intro u
    by_cases b : i = 0
    · subst i
      by_cases z : j = 1
      · intro k l r; omega
      have one : edge h 1 (j+1) = 1 := edge_yes (by omega) u
      have x := one_degree v (by omega)
      rcases e.2 with t|⟨t, g, a, b⟩
      · have s : L h 1 2 = 1 := by rw [L, unit, adjacent]
        have := no_more h (by omega : 1 ≤ 2) (by omega : 2 < j+1) q (by omega)
        omega
      · by_cases y : j = 2
        · subst j
          apply short
          simp [trim, t, g]
          omega
        have s : L h 1 3 = 2 := by
          have w : Visible h 1 3 := short h 1 (by change 2*h 2 ≤ h 1 + h 3; omega)
          rw [L, last _ (by decide : 1 ≤ 2), unit, adjacent, edge_yes (by decide) w]
        have := no_more h (by omega : 1 ≤ 3) (by omega : 3 < j+1) q (by omega)
        omega
    exact trim_preserves p (by omega) u
  by_cases u : Visible (trim h) i j
  · rw [edge_yes p u, edge_yes (by omega) (eq.mp u)]
  · have : ¬ Visible h (i+1) (j+1) := fun z => u (eq.mpr z)
    simp [edge, u, this]

/-- Delete the leftmost rooftop and lower its sole neighbor by one. -/
theorem trim_valid (v : Valid h n) (e : TrimPrefix h n) (p : 0 < n) :
    Valid (trim h) (n-1) := by
  intro x a
  have r : R (trim h) 0 x = R h 1 (x+1) :=
    shift_seg (fun i => edge (trim h) i x) (fun i => edge h i (x+1)) (Nat.zero_le _)
      (fun _ _ l => trim_edges v e l (by omega))
  have l : L (trim h) x (n-1) = L h (x+1) n := by
    unfold L
    rw [shift_seg _ (fun y => edge h (x+1) (y+1)) a
        (fun y _ _ => trim_edges v e (by omega) (by omega)), Nat.sub_add_cancel p]
  rw [r, l]
  by_cases b : x = 0
  · subst x
    rw [trim, ite_eq_left rfl, R, empty, Nat.zero_add, one_degree v p]
    change 1 + L h 1 n - 1 = L h 1 n
    omega
  · have s : R h 0 (x+1) = R h 1 (x+1) := by
      rw [R, divide _ (by omega : 0 ≤ 1) (by omega : 1 ≤ x+1), unit,
        first_blocked v e.1 (by omega) (by omega), Nat.zero_add]
      rfl
    rw [trim, ite_eq_right b, v (x+1) (by omega), s]

theorem trim_budget (v : Valid h n) (e : TrimPrefix h n) (p : 0 < n) :
    total (trim h) n + 2 = total h (n+1) := by
  have d := shift_seg (trim h) h (show 1 ≤ n from p)
    (fun x a _ => by simp [trim, Nat.ne_of_gt a])
  have t : 1 ≤ h 1 := by have := one_degree v p; omega
  have u := total_mono (trim h) (show 1 ≤ n from p)
  have w := total_mono h (show 2 ≤ n+1 by omega)
  have m : total h 2 = h 0 + h 1 := by simp [total]
  have r : total (trim h) 1 = h 1 - 1 := by simp [total, trim]
  unfold seg at d
  change total (trim h) n - total (trim h) 1 = total h (n+1) - total h 2 at d
  rw [r] at u d
  rw [m, e.1] at w d
  omega

/-- The OEIS conjecture holds for this step whenever some minimizer has the
stated local prefix. -/
theorem step_of_prefix (p : 0 < n) (v : Valid h n)
    (m : total h (n+1) = a (n+1)) (e : TrimPrefix h n) :
    a n + 2 ≤ a (n+1) := by
  have l : a n ≤ total (trim h) n :=
    (a_minimum n).2 _ ⟨trim h, fun _ => trim_valid v e p, rfl⟩
  have := trim_budget v e p
  omega

end Skyline

#print axioms Skyline.visible_line
#print axioms Skyline.handshake
#print axioms Skyline.chord_edges
#print axioms Skyline.endpoint_degrees
#print axioms Skyline.budget_bound
#print axioms Skyline.budget_quadratic
#print axioms Skyline.flat
#print axioms Skyline.a_minimum
#print axioms Skyline.a_zero
#print axioms Skyline.a_even
#print axioms Skyline.a_linear
#print axioms Skyline.a_lower
#print axioms Skyline.trim_valid
#print axioms Skyline.trim_budget
#print axioms Skyline.step_of_prefix
