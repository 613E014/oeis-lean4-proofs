import Std

/-!
# A227134 + A227135 = A182372

A finite coefficient proof of Arndt's partition conjecture. A binary word
records membership in the set at successive positions. The perimeter counts
an occupied position unless both neighboring positions are also occupied.

The key statistic on sets is their pattern of runs, recording one bit per
maximal occupied interval according as it has one or two boundary points.
Pairing the two possible first bits removes a run by the same recurrence
as for weakly increasing slack in the two partition families.
-/
namespace AltPartitions

/-! ## Finite counting tools -/

private def acc {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + acc xs f

private theorem acc_map {α β : Type} (l : List α) (f : α → β) (g : β → Nat) :
    acc (l.map f) g = acc l (fun x => g (f x)) := by
  induction l <;> simp [acc, *]

private theorem acc_app {α : Type} (l r : List α) (f : α → Nat) :
    acc (l ++ r) f = acc l f + acc r f := by
  induction l <;> simp [acc, Nat.add_assoc, *]

private theorem acc_eq {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : acc l f = acc l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [acc, acc, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem acc_plus {α : Type} (l : List α) (f g : α → Nat) :
    acc l (fun x => f x + g x) = acc l f + acc l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [acc, ih]; omega

private theorem acc_zero {α : Type} {l : List α} {f : α → Nat}
    (h : ∀ x ∈ l, f x = 0) : acc l f = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [acc, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem acc_swap {α β : Type} (l : List α) (r : List β) (f : α → β → Nat) :
    acc l (fun x => acc r (f x)) = acc r (fun y => acc l (fun x => f x y)) := by
  induction l with
  | nil => exact (acc_zero (by intro _ _; rfl)).symm
  | cons x xs ih => simp only [acc, acc_plus, ih]

private theorem acc_point {α : Type} [DecidableEq α] {l : List α} {z : α}
    (nd : l.Nodup) (m : z ∈ l) (c : Nat) :
    acc l (fun x => if x = z then c else 0) = c := by
  induction l with
  | nil => simp at m
  | cons x xs ih =>
    obtain ⟨u, v⟩ := List.nodup_cons.mp nd
    rw [acc]
    by_cases e : x = z
    · subst z
      rw [ite_eq_left rfl, acc_zero (by
        intro y hy; have nz : y ≠ x := fun eq => u (eq ▸ hy); simp [nz]), Nat.add_zero]
    · rw [ite_eq_right e, Nat.zero_add, ih v (by simpa [Ne.symm e] using m)]

private theorem prepend_nd {α : Type} {l : List (List α)} (x : α) (h : l.Nodup) :
    (l.map (x :: ·)).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  simpa only [ne_eq, List.cons.injEq, true_and] using h

/-- All binary membership words of prescribed length, with no multiplicity. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (words k).map (false :: ·) ++ (words k).map (true :: ·)

theorem words_spec (w : List Bool) (k : Nat) : w ∈ words k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons x xs => cases x <;> simp [words, ih]

theorem words_nodup (k : Nat) : (words k).Nodup := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words, List.nodup_append]
    refine ⟨prepend_nd _ ih, prepend_nd _ ih, ?_⟩
    intro x hx y hy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    simp

private theorem branch (l : Nat) (f : List Bool → Nat) :
    acc (words (l+1)) f = acc (words l) (fun xs => f (false :: xs)) +
      acc (words l) (fun xs => f (true :: xs)) := by
  rw [words, acc_app, acc_map, acc_map]

/-! ## Ordinary slack coefficients

P k s n is the coefficient of q^n in q^s / D_k, D_k = ∏_{i=1}^k (1−q^i).
The defining recurrence is finite. No generating function identity is assumed.
-/

def P (k s n : Nat) : Nat :=
  match k with
  | 0 => if s = n then 1 else 0
  | j+1 => if n < s then 0 else P j s n + P (j+1) (s+(j+1)) n
termination_by (k, n+1-s)
decreasing_by all_goals omega

private theorem P_above {n s : Nat} (k : Nat) (lt : n < s) : P k s n = 0 := by
  cases k with
  | zero => rw [P, ite_eq_right (by omega)]
  | succ j => rw [P, ite_eq_left lt]

theorem splitP (k s n : Nat) :
    P (k+1) s n = P k s n + P (k+1) (s+(k+1)) n := by
  by_cases l : n < s
  · rw [P_above _ l, P_above _ l, P_above _ (by omega)]
  rw [P, ite_eq_right l]

/-! ## The two alternating partition families -/

/-- At a position where repetition is allowed, the next minimum stays the
same. Otherwise it increases by one. The permission flips after each part. -/
def gap (p : Bool) : Nat := if p then 0 else 1

def Admissible : Bool → Nat → List Nat → Prop
  | _, _, [] => True
  | p, m, x :: xs => m ≤ x ∧ Admissible (!p) (x + gap p) xs

/-- All length-k sorted partitions with lower bound m and upper bound m+w
(exclusive). The two branches skip m or take m as the next part. -/
def partitions (p : Bool) (k m w : Nat) : List (List Nat) :=
  match k, w with
  | 0, _ => [[]]
  | _+1, 0 => []
  | j+1, l+1 =>
    partitions p (j+1) (m+1) l ++
      (partitions (!p) j (m+gap p) (l+1-gap p)).map (m :: ·)
termination_by k+w
decreasing_by all_goals omega

theorem partitions_spec (p : Bool) (k m w : Nat) (xs : List Nat) :
    xs ∈ partitions p k m w ↔ xs.length = k ∧ Admissible p m xs ∧ ∀ x ∈ xs, x < m+w := by
  cases k with
  | zero => cases xs <;> simp [partitions, Admissible]
  | succ j =>
    cases w with
    | zero =>
      cases xs with
      | nil => simp [partitions]
      | cons y ys =>
        simp only [partitions, List.not_mem_nil, Admissible]
        constructor
        · exact False.elim
        · intro h
          have := h.2.2 y (by simp)
          omega
    | succ l =>
      rw [partitions, List.mem_append, partitions_spec p (j+1) (m+1) l xs]
      cases xs with
      | nil => simp
      | cons y ys =>
        have g : gap p ≤ 1 := by cases p <;> decide
        have eq : (m+gap p)+(l+1-gap p) = m+(l+1) := by omega
        have eq' : m+1+l = m+(l+1) := by omega
        rw [show (y :: ys) ∈ (partitions (!p) j (m+gap p) (l+1-gap p)).map (m :: ·) ↔
            m = y ∧ ys ∈ partitions (!p) j (m+gap p) (l+1-gap p) by simp; grind,
          partitions_spec (!p) j (m+gap p) (l+1-gap p) ys, eq, eq']
        simp only [Admissible, List.length_cons, Nat.succ.injEq, List.forall_mem_cons]
        grind
termination_by k+w
decreasing_by all_goals omega

theorem partitions_nodup (p : Bool) (k m w : Nat) : (partitions p k m w).Nodup := by
  cases k with
  | zero => simp [partitions]
  | succ j =>
    cases w with
    | zero => simp [partitions]
    | succ l =>
      rw [partitions, List.nodup_append]
      refine ⟨partitions_nodup p (j+1) (m+1) l,
        prepend_nd _ (partitions_nodup (!p) j (m+gap p) (l+1-gap p)), ?_⟩
      intro x hx y hy e
      obtain ⟨ys, _, rfl⟩ := List.mem_map.mp hy
      subst x
      have h := ((partitions_spec _ _ _ _ _).mp hx).2.1
      rw [Admissible] at h
      omega
termination_by k+w
decreasing_by all_goals omega

private theorem part_bounds {m : Nat} {p : Bool} {xs : List Nat}
    (pos : 1 ≤ m) (a : Admissible p m xs) :
    xs.length ≤ xs.sum ∧ ∀ x ∈ xs, x ≤ xs.sum := by
  induction xs generalizing p m with
  | nil => simp
  | cons y ys ih =>
    rw [Admissible] at a
    obtain ⟨l, u⟩ := ih (by omega : 1 ≤ y + gap p) a.2
    rw [List.sum_cons, List.length_cons]
    refine ⟨by omega, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · omega
    · have := u x hx
      omega

/-- The bounds in the finite enumeration lose no admissible partition of n. -/
theorem partitions_exact (p : Bool) (n : Nat) (xs : List Nat) (s : xs.sum = n) :
    Admissible p 1 xs ↔
      xs.length ∈ List.range (n+1) ∧ xs ∈ partitions p xs.length 1 n := by
  rw [List.mem_range, partitions_spec]
  constructor
  · intro a
    obtain ⟨l, u⟩ := part_bounds (Nat.le_refl _) a
    refine ⟨by omega, rfl, a, ?_⟩
    intro x hx
    have := u x hx
    omega
  · exact fun h => h.2.2.1

def partCount (p : Bool) (k n : Nat) : Nat :=
  acc (partitions p k 1 n) (fun xs => if xs.sum = n then 1 else 0)

def A227134 (n : Nat) : Nat := acc (List.range (n+1)) (fun k => partCount true k n)
def A227135 (n : Nat) : Nat := acc (List.range (n+1)) (fun k => partCount false k n)

private def base : Bool → Nat → Nat → Nat
  | _, 0, _ => 0
  | p, j+1, m => m + base (!p) j (m+gap p)

private theorem base_next (p : Bool) (j m : Nat) :
    base p j (m+1) = base p j m + j := by
  induction j generalizing p m with
  | zero => simp [base]
  | succ j ih =>
    rw [base, base, show m+1+gap p=m+gap p+1 by omega, ih]
    omega

private theorem part_coeff (p : Bool) (k m w s n : Nat) (hi : n < m+w) :
    acc (partitions p k m w) (fun xs => if s + xs.sum = n then 1 else 0) =
      P k (s + base p k m) n := by
  cases k with
  | zero => simp [partitions, acc, P, base]; rfl
  | succ j =>
    cases w with
    | zero =>
      rw [partitions, acc, P_above _ (by rw [base]; omega)]
    | succ l =>
      rw [partitions, acc_app, acc_map, part_coeff p (j+1) (m+1) l s n (by omega)]
      have g : gap p ≤ 1 := by cases p <;> decide
      have take := part_coeff (!p) j (m+gap p) (l+1-gap p) (s+m) n (by omega)
      simp only [List.sum_cons, ← Nat.add_assoc]
      rw [take, base_next, splitP (k := j) (s := s + base p (j+1) m)]
      rw [base]
      simp only [Nat.add_assoc]; exact Nat.add_comm _ _
termination_by k+w
decreasing_by all_goals omega

private theorem part_base (p : Bool) (k n : Nat) :
    partCount p k n = P k (base p k 1) n := by
  simpa [partCount] using part_coeff p k 1 n 0 n (by omega)

/-! ## Characteristic words and the exact perimeter statistic -/

/-- At position m, a missing bit contributes zero. An occupied bit contributes
m unless both its predecessor and successor are occupied. Outside the word the
next bit is false. The initial predecessor is also false. -/
def perimeter (prev : Bool) (m : Nat) : List Bool → Nat
  | [] => 0
  | b :: xs =>
    (if b && !(prev && xs.headD false) then m else 0) + perimeter b (m+1) xs

/-- A run is recorded at its start. Its bit is true precisely when the run
has a second endpoint distinct from the first one. -/
def pattern (prev : Bool) : List Bool → List Bool
  | [] => []
  | b :: xs =>
    if b && !prev then xs.headD false :: pattern b xs else pattern b xs

theorem pattern_length (p : Bool) (xs : List Bool) : (pattern p xs).length ≤ xs.length := by
  induction xs generalizing p with
  | nil => simp [pattern]
  | cons b xs ih =>
    have := ih b
    rw [pattern]
    split <;> simp only [List.length_cons] <;> omega

/-- Any finite set of perimeter n lies in {0,...,n}: its largest element
contributes to the perimeter even if it has a predecessor. -/
theorem last_contributes (xs : List Bool) (p : Bool) (m : Nat) :
    m + xs.length ≤ perimeter p m (xs ++ [true]) := by
  induction xs generalizing p m with
  | nil => cases p <;> simp [perimeter]
  | cons b xs ih =>
    have u := ih b (m+1)
    rw [List.cons_append, perimeter, List.length_cons]
    omega

def A182372 (n : Nat) := acc (words (n+1)) (fun xs =>
  if perimeter false 0 xs = n then 1 else 0)

/-- Fix a pattern and a weight already spent before scanning the word. -/
private def hit (p : Bool) (m s n : Nat) (r xs : List Bool) : Nat :=
  if pattern p xs = r then if s + perimeter p m xs = n then 1 else 0 else 0

private def C (m w s n : Nat) (r : List Bool) :=
  acc (words w) (fun xs => hit false m s n r xs)

/-- Count a pending right endpoint. The first occupied bit is forced
and the preceding bit was occupied. -/
private def F (m w s n : Nat) (r : List Bool) :=
  acc (words w) (fun xs => hit true m s n r (true :: xs))

private theorem C_empty (m w s n : Nat) :
    C m w s n [] = if s = n then 1 else 0 := by
  induction w generalizing m with
  | zero => simp [C, words, acc, hit, pattern, perimeter]; rfl
  | succ w ih =>
    unfold C
    rw [branch]
    have a : acc (words w) (fun xs => hit false m s n [] (true :: xs)) = 0 := by
      apply acc_zero; intro x _; simp [hit, pattern]
    rw [a, Nat.add_zero]
    simpa [C, hit, pattern, perimeter] using ih (m+1)

private theorem C_none (m s n : Nat) (r : List Bool) :
    C m 0 s n r = if [] = r then if s = n then 1 else 0 else 0 := by
  simp [C, words, acc, hit, pattern, perimeter]; rfl

private theorem F_step (m w s n : Nat) (r : List Bool) :
    F m (w+1) s n r = C (m+2) w (s+m) n r + F (m+1) w s n r := by
  unfold F C
  rw [branch]
  simp [hit, pattern, perimeter, Nat.add_assoc]

private theorem C_single (m w s n : Nat) (r : List Bool) :
    C m (w+1) s n (false :: r) =
      C (m+1) w s n (false :: r) + C (m+2) (w-1) (s+m) n r := by
  unfold C
  rw [branch]
  congr 1
  · simp [hit, pattern, perimeter]
  · cases w with
    | zero => simp [words, acc, hit, pattern, perimeter]; rfl
    | succ w =>
      rw [branch, Nat.add_sub_cancel]
      rw [acc_zero (f := fun xs => hit false m s n (false :: r) (true :: true :: xs))
        (by intro _ _; simp [hit, pattern]), Nat.add_zero]
      simp [hit, pattern, perimeter, Nat.add_assoc]

/-- A pending run end behaves like a singleton after any initial skipped
positions. The skipped positions represent the run's interior. -/
private theorem F_single (m w s n : Nat) (r : List Bool) :
    F m w s n r = C m (w+1) s n (false :: r) := by
  induction w generalizing m with
  | zero =>
    rw [C_single, C_none, C_none]
    simp [F, words, acc, hit, pattern, perimeter]
  | succ w ih =>
    rw [F_step, C_single, Nat.add_sub_cancel, ih, Nat.add_comm]

private theorem C_double (m w s n : Nat) (r : List Bool) :
    C m (w+1) s n (true :: r) =
      C (m+1) w s n (true :: r) + C (m+1) w (s+m) n (false :: r) := by
  unfold C
  rw [branch]
  congr 1
  · simp [hit, pattern, perimeter]
  · cases w with
    | zero => simp [words, acc, hit, pattern, perimeter]
    | succ w =>
      rw [branch]
      rw [acc_zero (f := fun xs => hit false m s n (true :: r) (true :: false :: xs))
        (by intro _ _; simp [hit, pattern]), Nat.zero_add]
      change _ = C (m+1) (w+1) (s+m) n (false :: r)
      rw [← F_single]
      unfold F
      apply acc_eq
      intro x _
      simp [hit, pattern, perimeter, Nat.add_assoc]

/-- Number of boundary points in a pattern of runs. -/
private def points : List Bool → Nat
  | [] => 0
  | false :: rs => points rs + 1
  | true :: rs => points rs + 2

/-- Minimum possible perimeter: place the first start at m, a second
endpoint one unit later if present, and leave one hole between runs. -/
private def least : List Bool → Nat → Nat
  | [], _ => 0
  | false :: rs, m => m + least rs (m+2)
  | true :: rs, m => m + ((m+1) + least rs (m+3))

private theorem least_next (r : List Bool) (m : Nat) :
    least r (m+1) = least r m + points r := by
  induction r generalizing m with
  | nil => simp [least, points]
  | cons b r ih =>
    cases b with
    | false =>
      rw [least, least, points, show m+1+2=m+2+1 by omega, ih]
      omega
    | true =>
      rw [least, least, points, show m+1+3=m+3+1 by omega, ih]
      omega

/-- An unrestricted slack variable for each endpoint. This coefficient
statement is proved from the actual membership words by induction on width. -/
private theorem set_coeff (m w s n : Nat) (r : List Bool) (bound : n < m+w) :
    C m w s n r = P (points r) (s + least r m) n := by
  cases r with
  | nil => rw [C_empty, points, least, Nat.add_zero, P]
  | cons b r =>
    cases w with
    | zero =>
      rw [C_none, ite_eq_right (by simp)]
      cases b <;> rw [least, P_above _ (by omega)]
    | succ w =>
      cases b with
      | false =>
        rw [C_single, set_coeff (m+1) w s n (false :: r) (by omega),
          set_coeff (m+2) (w-1) (s+m) n r (by omega), least_next, points]
        rw [splitP (points r) (s + least (false :: r) m) n, least]
        simp only [Nat.add_assoc]
        exact Nat.add_comm _ _
      | true =>
        rw [C_double, set_coeff (m+1) w s n (true :: r) (by omega),
          set_coeff (m+1) w (s+m) n (false :: r) (by omega), least_next, points, points]
        rw [splitP (points r+1) (s + least (true :: r) m) n, least, least]
        simp only [Nat.add_assoc]
        exact Nat.add_comm _ _
termination_by w
decreasing_by all_goals omega

/-! ## Summing over run patterns -/

def byRuns (n a : Nat) := acc (words a) (C 0 (n+1) 0 n)

theorem byRuns_spec (n a : Nat) :
    byRuns n a = acc (words (n+1)) (fun xs =>
      if (pattern false xs).length = a then
        if perimeter false 0 xs = n then 1 else 0
      else 0) := by
  unfold byRuns C
  rw [acc_swap (words a) (words (n+1)) (hit false 0 0 n)]
  apply acc_eq
  intro x _
  by_cases h : (pattern false x).length = a
  · rw [ite_eq_left h]
    have m := (words_spec _ _).mpr h
    simpa [hit, eq_comm] using acc_point (words_nodup _) m (if perimeter false 0 x = n then 1 else 0)
  · rw [ite_eq_right h]
    apply acc_zero
    intro r hr
    have ne : pattern false x ≠ r := by
      intro e
      exact h (e ▸ (words_spec _ _).mp hr)
    simp [hit, ne]

private theorem byRuns_zero (n : Nat) : byRuns n 0 = if n = 0 then 1 else 0 := by
  simp [byRuns, words, acc, C_empty, eq_comm]

private theorem set_sum (n : Nat) :
    A182372 n = acc (List.range (n+2)) (byRuns n) := by
  let patterns := fun a => words a
  let val := fun x => if perimeter false 0 x = n then 1 else 0
  have h (x : List Bool) (hx : x ∈ words (n+1)) :
      val x = acc (List.range (n+2)) (fun a =>
        acc (patterns a) (fun r => hit false 0 0 n r x)) := by
    let z := pattern false x
    have hz : z.length < n+2 :=
      Nat.lt_of_le_of_lt (pattern_length false x)
        (by have := (words_spec _ _).mp hx; omega)
    rw [← acc_point (List.nodup_range (n := n+2)) (List.mem_range.mpr hz) (val x)]
    apply acc_eq
    intro a _
    by_cases eq : a = z.length
    · subst a
      rw [ite_eq_left rfl]
      have h1 : z ∈ words z.length := (words_spec _ _).mpr rfl
      simpa [patterns, val, hit, z, eq_comm] using (acc_point (words_nodup _) h1 (val x)).symm
    · rw [ite_eq_right eq]
      symm
      apply acc_zero
      intro r hr
      have l := (words_spec _ _).mp hr
      have ne : z ≠ r := by intro e; rw [e, l] at eq; contradiction
      exact ite_eq_right ne
  unfold A182372
  change acc (words (n+1)) val = _
  rw [acc_eq h]
  rw [acc_swap (words (n+1)) (List.range (n+2))
    (fun x a => acc (patterns a) (fun r => hit false 0 0 n r x))]
  apply acc_eq
  intro a _
  exact acc_swap (words (n+1)) (words a) (fun x r => hit false 0 0 n r x)

/-- At m = 0 fix the first endpoint at zero (one fewer gap).
At m = 1 all endpoints are positive and their initial gap is free.
Larger m arise when removing runs from the front. -/
private def layer (a m s n : Nat) :=
  acc (words a) (fun r => P (points r + m - 1) (s + least r m) n)

private theorem byRuns_split (a n : Nat) :
    byRuns n (a+1) = layer (a+1) 0 0 n + layer (a+1) 1 0 n := by
  unfold byRuns layer
  rw [← acc_plus]
  apply acc_eq
  intro r hr
  rw [set_coeff _ _ _ _ _ (by omega), least_next r 0]
  have ne : 0 < points r := by
    have h := (words_spec _ _).mp hr
    cases r with
    | nil => simp at h
    | cons b r => cases b <;> simp [points]
  simp only [Nat.zero_add, Nat.add_zero, Nat.add_sub_cancel]
  have u := splitP (points r-1) (least r 0) n
  rwa [Nat.sub_add_cancel ne] at u

/-- For a fixed suffix, the extra cost of a two-endpoint first run
is exactly the new denominator index. Pair these two patterns. -/
private theorem layer_step (a m s n : Nat) :
    layer (a+1) m s n = layer a (m+2) (s+m) n := by
  unfold layer
  rw [branch, ← acc_plus]
  apply acc_eq
  intro r _
  simp only [points, least]
  rw [show points r+1+m-1 = points r+m by omega,
    show points r+2+m-1 = points r+m+1 by omega,
    show points r+(m+2)-1 = points r+m+1 by omega]
  rw [show s+(m+least r (m+2)) = s+m+least r (m+2) by omega,
    show s+(m+((m+1)+least r (m+3))) = s+m+least r (m+2)+(points r+m+1) by
      have e : least r (m+3) = least r (m+2) + points r := least_next r (m+2)
      omega]
  exact (splitP _ _ _).symm

private def offset : Nat → Nat → Nat
  | 0, _ => 0
  | a+1, m => m + offset a (m+2)

private theorem offset_value (a m : Nat) : offset a m + a = a*m + a*a := by
  induction a generalizing m with
  | zero => simp [offset]
  | succ a ih =>
    rw [offset]
    have := ih (m+2)
    grind

private theorem layer_eval (a m s n : Nat) :
    layer a m s n = P (2*a+m-1) (s + offset a m) n := by
  induction a generalizing m s with
  | zero => simp [layer, words, acc, points, least, offset]
  | succ a ih =>
    rw [layer_step, ih, offset, show 2*a+(m+2)-1=2*(a+1)+m-1 by omega, Nat.add_assoc]

private theorem part_formulas (a : Nat) :
    base true (2*a) 1 = a*(a+1) ∧
    base false (2*a) 1 = a*(a+2) ∧
    base true (2*a+1) 1 = (a+1)*(a+1) ∧
    base false (2*a+1) 1 = a*a+3*a+1 := by
  induction a with
  | zero => decide
  | succ a ih =>
    have two (p : Bool) (k : Nat) :
        base p (k+2) 1 = 2 + gap p + (base p k 1 + k) := by
      have e := base_next p k 1
      rw [base, base, Bool.not_not, show 1+gap p+gap (!p) = 1+1 by cases p <;> decide, e]
      omega
    rw [show 2*(a+1)=2*a+2 by omega, show 2*a+2+1=2*a+1+2 by omega,
      two true (2*a), two false (2*a), two true (2*a+1), two false (2*a+1)]
    have f : gap false = 1 := rfl
    have t : gap true = 0 := rfl
    grind

/-- Every nonempty run count contributes exactly four partition classes. -/
theorem run_identity (n a : Nat) :
    byRuns n (a+1) = partCount true (2*a) n + partCount false (2*a+1) n +
      (partCount true (2*a+1) n + partCount false (2*a+2) n) := by
  have h := part_formulas a
  have e0 : offset (a+1) 0 = a*(a+1) := by have := offset_value (a+1) 0; grind
  have e1 : offset (a+1) 1 = (a+1)*(a+1) := by have := offset_value (a+1) 1; grind
  have h₂ : base false (2*a+2) 1 = (a+1)*(a+3) := by
    have u := (part_formulas (a+1)).2.1
    rwa [show 2*(a+1)=2*a+2 by omega] at u
  rw [byRuns_split, layer_eval, layer_eval, e0, e1, Nat.zero_add, Nat.zero_add,
    show 2*(a+1)+0-1=2*a+1 by omega, show 2*(a+1)+1-1=2*a+2 by omega]
  rw [splitP (2*a), splitP (2*a+1) ((a+1)*(a+1))]
  simp only [part_base, h.1, h.2.2.1, h.2.2.2, h₂]
  rw [show a*(a+1)+(2*a+1) = a*a+3*a+1 by grind,
      show (a+1)*(a+1)+(2*a+2) = (a+1)*(a+3) by grind]

private def subtotal (p : Bool) (n k : Nat) :=
  acc (List.range k) (fun j => partCount p j n)

private theorem subtotal_succ (p : Bool) (n k : Nat) :
    subtotal p n (k+1) = subtotal p n k + partCount p k n := by
  simp [subtotal, List.range_succ, acc_app, acc]

private theorem sum_runs (n a : Nat) :
    acc (List.range (a+1)) (byRuns n) =
      subtotal true n (2*a) + subtotal false n (2*a+1) := by
  induction a with
  | zero =>
    simp [subtotal, List.range_succ, acc, byRuns_zero, part_base, base, P, eq_comm]
  | succ a ih =>
    rw [List.range_succ, acc_app, ih, acc, acc, run_identity]
    rw [show 2*(a+1)=2*a+2 by omega]
    rw [subtotal_succ true n (2*a+1), subtotal_succ true n (2*a),
      subtotal_succ false n (2*a+2), subtotal_succ false n (2*a+1)]
    omega

private theorem part_long (p : Bool) {n k : Nat} (e : n < k) :
    partCount p k n = 0 := by
  rw [part_base, base_next p k 0, P_above _ (by omega)]

private theorem subtotal_stable (p : Bool) {n k : Nat} (l : n+1 ≤ k) :
    subtotal p n k = subtotal p n (n+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases q : k = n
    · rw [q]
    rw [subtotal_succ, part_long p (by omega : n < k), Nat.add_zero, ih (by omega)]

/-- Joerg Arndt's conjecture, including the empty partition in each class
and the two sets of perimeter zero. -/
theorem arndt (n : Nat) : A227134 n + A227135 n = A182372 n := by
  rw [set_sum, sum_runs n (n+1), subtotal_stable true (by omega : n+1 ≤ 2*(n+1)),
    subtotal_stable false (by omega : n+1 ≤ 2*(n+1)+1)]
  rfl

/-! ## Coefficient form of the corrected A182372 generating function -/

/-- Quarter-square A002620(t). -/
def quarter (t : Nat) := (t/2) * ((t+1)/2)

theorem length_terms (k n : Nat) :
    partCount true k n = P k (quarter (k+1)) n ∧
    partCount false k n = P k (quarter (k+1) + k/2) n := by
  rw [part_base,part_base]
  obtain ⟨e,f,g,h⟩ := part_formulas (k/2)
  unfold quarter
  rcases (by omega : k=2*(k/2) ∨ k=2*(k/2)+1) with u|u
  · rw [← u] at e f
    rw [e,f,show (k+1)/2=k/2 by omega,show (k+1+1)/2=k/2+1 by omega]
    rw [show k/2*(k/2+2)=k/2*(k/2+1)+k/2 by rw [Nat.mul_succ]]
    exact ⟨rfl,rfl⟩
  · rw [← u] at g h
    rw [g,h,show (k+1)/2=k/2+1 by omega,show (k+1+1)/2=k/2+1 by omega]
    rw [show k/2*(k/2)+3*(k/2)+1=(k/2+1)*(k/2+1)+k/2 by grind]
    exact ⟨rfl,rfl⟩

/-- For length k the leading exponent is A002620(k+1).
The k=0 and k=1 terms together give the coefficients of 2/(1-q). -/
theorem corrected_series (n : Nat) :
    A182372 n = ((List.range (n+1)).map fun k =>
      P k (quarter (k+1)) n + P k (quarter (k+1) + k/2) n).sum := by
  rw [← arndt,A227134,A227135,← acc_plus]
  have eq (l : List Nat) (f : Nat → Nat) : acc l f = (l.map f).sum := by
    induction l <;> simp [acc, *]
  rw [← eq]
  apply acc_eq
  intro k _
  rw [(length_terms k n).1,(length_terms k n).2]

end AltPartitions

#print axioms AltPartitions.words_spec
#print axioms AltPartitions.words_nodup
#print axioms AltPartitions.partitions_spec
#print axioms AltPartitions.partitions_nodup
#print axioms AltPartitions.partitions_exact
#print axioms AltPartitions.pattern_length
#print axioms AltPartitions.last_contributes
#print axioms AltPartitions.byRuns_spec
#print axioms AltPartitions.run_identity
#print axioms AltPartitions.arndt
#print axioms AltPartitions.splitP
#print axioms AltPartitions.length_terms
#print axioms AltPartitions.corrected_series
