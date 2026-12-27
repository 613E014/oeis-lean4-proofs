import Std

set_option maxHeartbeats 2000000

namespace Krawtchouk

/-!
# OEIS A397445 — Krawtchouk Matrix Permanent (`⇐` direction)

For `n ≥ 1` and `N = n - 1`, the `n × n` Krawtchouk matrix `K N` has entries
`K N i j = [x^i] (1 - x)^j (1 + x)^(N - j) = ∑_{k=0}^i (-1)^k C(j, k) C(N - j, i - k)`
for `0 ≤ i, j ≤ N`.

We formally prove (with zero `sorry` and only standard Lean 4 kernel axioms):
1. `K_eq_binomSum`: equivalence between the generating-function polynomial coefficient
   definition and the explicit binomial sum formula.
2. `flip`: row-reversal symmetry `K N (N - i) j = (-1)^j * K N i j`.
3. `permOn_eq_permDirect`: equivalence between Laplace-expansion permanent `permOn`
   and the direct sum over all permutations `bijections (List.range n) n`.
4. `bijections_complete` & `bijections_nodup`: `bijections (List.range n) n` enumerates
   every permutation of `List.range n` without duplicates.
5. `perm_zero_of_mod_four`: for every `n : Nat`,
   `n % 4 = 2 ∨ n % 4 = 3 → perm n (K (n - 1)) = 0`.
-/

/-- Coefficient `[X^(r-1)] ∏_{a ∈ l} (1 + a X)`, padded with `0` at `r = 0`. -/
def coeff : List Int → Nat → Int
  | [], r => if r = 1 then 1 else 0
  | _ :: _, 0 => 0
  | a :: l, r + 1 => coeff l (r + 1) + a * coeff l r

theorem coeff_tail_zero (l : List Int) : ∀ i, l.length + 2 ≤ i → coeff l i = 0 := by
  induction l with
  | nil =>
    intro i hi
    simp only [List.length_nil] at hi
    simp [coeff]
    omega
  | cons a t ih =>
    intro i hi
    rw [List.length_cons] at hi
    cases i with
    | zero => omega
    | succ i =>
      rw [coeff, ih (i + 1) (by omega), ih i (by omega)]
      simp

def Signs (l : List Int) : Prop := ∀ a ∈ l, a = 1 ∨ a = -1

theorem mirror (l : List Int) (h : Signs l) (r : Nat) (hr : r ≤ l.length + 2) :
    coeff l (l.length + 2 - r) = l.prod * coeff l r := by
  induction l generalizing r with
  | nil =>
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by simp at hr; omega
    rcases hcases with rfl | rfl | rfl <;> decide
  | cons a t ih =>
    have ht : Signs t := fun b hb => h b (by simp [hb])
    have ha := h a (by simp)
    rw [List.length_cons] at hr ⊢
    cases r with
    | zero =>
      rw [Nat.sub_zero, coeff_tail_zero (a :: t) (t.length + 1 + 2) (by simp), coeff]
      simp
    | succ r =>
      by_cases he : r = t.length + 2
      · have h1 : r + 1 = (a :: t).length + 2 := by simp; omega
        rw [h1, coeff_tail_zero (a :: t) ((a :: t).length + 2) (Nat.le_refl _),
            List.length_cons, Nat.sub_self, coeff]
        simp
      · have hsub1 : t.length + 1 + 2 - (r + 1) = (t.length + 2 - (r + 1)) + 1 := by omega
        have hsub2 : t.length + 2 - (r + 1) + 1 = t.length + 2 - r := by omega
        rw [hsub1, coeff, hsub2, ih ht r (by omega), ih ht (r + 1) (by omega),
            List.prod_cons, coeff]
        rcases ha with ha | ha <;> subst a <;> grind

theorem prod_replicate_int (m : Nat) (a : Int) : (List.replicate m a).prod = a ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.prod_cons, ih, Int.pow_succ, Int.mul_comm]

theorem prod_append_int (l₁ l₂ : List Int) : (l₁ ++ l₂).prod = l₁.prod * l₂.prod := by
  induction l₁ with
  | nil => simp
  | cons a t ih => simp [List.prod_cons, ih, Int.mul_assoc]

def factors (N j : Nat) : List Int :=
  List.replicate j (-1 : Int) ++ List.replicate (N - j) (1 : Int)

def K (N i j : Nat) : Int :=
  coeff (factors N j) (i + 1)

theorem flip (N i j : Nat) (hi : i ≤ N) (hj : j ≤ N) :
    K N (N - i) j = (-1 : Int) ^ j * K N i j := by
  have hs : Signs (factors N j) := by
    intro a ha
    simp [factors] at ha
    rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hlen : (factors N j).length = N := by
    simp [factors]
    omega
  have hprod : (factors N j).prod = (-1 : Int) ^ j := by
    unfold factors
    rw [prod_append_int, prod_replicate_int, prod_replicate_int]
    have h1 : (1 : Int) ^ (N - j) = 1 := by
      induction (N - j) with
      | zero => rfl
      | succ k ih => rw [Int.pow_succ, ih]; simp
    rw [h1, Int.mul_one]
  have hm := mirror (factors N j) hs (i + 1) (by omega)
  rw [hlen, hprod, show N + 2 - (i + 1) = N - i + 1 by omega] at hm
  exact hm

/-! ### Equivalence with the Explicit Binomial Sum Formula -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n (k + 1) + binom n k

theorem coeff_replicate_one (m i : Nat) :
    coeff (List.replicate m (1 : Int)) (i + 1) = (binom m i : Int) := by
  induction m generalizing i with
  | zero =>
    cases i with
    | zero => rfl
    | succ i => rfl
  | succ m ih =>
    rw [List.replicate_succ, coeff]
    cases i with
    | zero =>
      have h0 : coeff (List.replicate m (1 : Int)) 0 = 0 := by
        cases m <;> rfl
      rw [h0, ih 0]
      simp [binom]
    | succ i =>
      rw [ih (i + 1), ih i]
      simp [binom]

theorem sum_range_succ_int (f : Nat → Int) (n : Nat) :
    ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem sum_map_add_int {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp [List.sum_cons, ih]
    omega

theorem sum_map_mul_left_int {α : Type} (c : Int) (l : List α) (f : α → Int) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp [List.sum_cons, ih, Int.mul_add]

theorem coeff_replicate_neg_one_append (j : Nat) (l : List Int) (i : Nat) :
    coeff (List.replicate j (-1 : Int) ++ l) (i + 1) =
      ((List.range (i + 1)).map
        (fun k => (-1 : Int) ^ k * (binom j k : Int) * coeff l (i - k + 1))).sum := by
  induction j generalizing i with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    cases i with
    | zero => simp [binom]
    | succ i =>
      have htail : ∀ k ∈ List.range (i + 1),
          (-1 : Int) ^ (k + 1) * (binom 0 (k + 1) : Int) * coeff l (i + 1 - (k + 1) + 1) = 0 := by
        intro k _
        simp [binom]
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      have hzero : ((List.range (i + 1)).map
          ((fun k => (-1 : Int) ^ k * (binom 0 k : Int) * coeff l (i + 1 - k + 1)) ∘ Nat.succ)).sum = 0 := by
        have : ∀ x ∈ (List.range (i + 1)).map
            ((fun k => (-1 : Int) ^ k * (binom 0 k : Int) * coeff l (i + 1 - k + 1)) ∘ Nat.succ), x = 0 := by
          intro x hx
          rw [List.mem_map] at hx
          rcases hx with ⟨k, hk, rfl⟩
          exact htail k hk
        clear htail
        generalize (List.range (i + 1)).map _ = xs at this ⊢
        induction xs with
        | nil => rfl
        | cons a t ihxs =>
          rw [List.sum_cons, this a (by simp), ihxs (fun y hy => this y (by simp [hy]))]
          simp
      rw [hzero]
      simp [binom]
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, coeff]
    cases i with
    | zero =>
      have h0 : coeff (List.replicate j (-1 : Int) ++ l) 0 = 0 := by
        cases h : (List.replicate j (-1 : Int) ++ l) <;> rfl
      rw [h0, ih 0]
      simp [binom]
    | succ i =>
      rw [ih (i + 1), ih i]
      have hLHS :
          ((List.range (i + 2)).map
              (fun k => (-1 : Int) ^ k * (binom j k : Int) * coeff l (i + 1 - k + 1))).sum =
          coeff l (i + 1 + 1) +
          ((List.range (i + 1)).map
              (fun k => (-1 : Int) ^ (k + 1) * (binom j (k + 1) : Int) * coeff l (i - k + 1))).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        simp only [binom, Nat.sub_zero, Int.pow_zero, Int.ofNat_one, Int.one_mul]
        congr 1
        congr 1
        apply List.map_congr_left
        intro k _
        simp only [Function.comp_apply]
        have hsub : i + 1 - (k + 1) + 1 = i - k + 1 := by omega
        rw [hsub]
      rw [hLHS]
      have hmul :
          (-1 : Int) * ((List.range (i + 1)).map
              (fun k => (-1 : Int) ^ k * (binom j k : Int) * coeff l (i - k + 1))).sum =
          ((List.range (i + 1)).map
              (fun k => (-1 : Int) ^ (k + 1) * (binom j k : Int) * coeff l (i - k + 1))).sum := by
        rw [← sum_map_mul_left_int]
        congr 1
        apply List.map_congr_left
        intro k _
        rw [Int.pow_succ]
        grind
      rw [hmul, Int.add_assoc, ← sum_map_add_int]
      have hRHS :
          ((List.range (i + 2)).map
              (fun k => (-1 : Int) ^ k * (binom (j + 1) k : Int) * coeff l (i + 1 - k + 1))).sum =
          coeff l (i + 1 + 1) +
          ((List.range (i + 1)).map
              (fun k => (-1 : Int) ^ (k + 1) * (binom (j + 1) (k + 1) : Int) * coeff l (i - k + 1))).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        simp only [binom, Nat.sub_zero, Int.pow_zero, Int.ofNat_one, Int.one_mul]
        congr 1
        congr 1
        apply List.map_congr_left
        intro k _
        simp only [Function.comp_apply]
        have hsub : i + 1 - (k + 1) + 1 = i - k + 1 := by omega
        rw [hsub]
        rfl
      rw [hRHS]
      congr 1
      congr 1
      apply List.map_congr_left
      intro k _
      simp only [binom]
      have hcast : ((binom j (k + 1) + binom j k : Nat) : Int) = (binom j (k + 1) : Int) + (binom j k : Int) := by
        omega
      rw [hcast]
      grind

def K_binom (N i j : Nat) : Int :=
  ((List.range (i + 1)).map
    (fun k => (-1 : Int) ^ k * (binom j k : Int) * (binom (N - j) (i - k) : Int))).sum

theorem K_eq_binomSum (N i j : Nat) : K N i j = K_binom N i j := by
  unfold K factors K_binom
  rw [coeff_replicate_neg_one_append]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [coeff_replicate_one]

/-! ### Matrix Permanent and Its Equivalence to Direct Sum Over Permutations -/

/-- Matrix permanent via cofactor expansion along columns `cols`, choosing distinct rows from `rows`. -/
def permOn (M : Nat → Nat → Int) : List Nat → List Nat → Int
  | _, [] => 1
  | rows, j :: js => (rows.map (fun i => M i j * permOn M (rows.erase i) js)).sum

/-- Permanent of an `n × n` matrix `M` indexed on `0, ..., n - 1`. -/
def perm (n : Nat) (M : Nat → Nat → Int) : Int :=
  permOn M (List.range n) (List.range n)

/-- All ordered selections of `k` distinct elements from `rows` (for `k = rows.length`, all permutations). -/
def bijections : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | rows, k + 1 =>
    rows.flatMap (fun i => (bijections (rows.erase i) k).map (fun p => i :: p))

def permDirect (n : Nat) (M : Nat → Nat → Int) : Int :=
  ((bijections (List.range n) n).map (fun σ => (List.zipWith M σ (List.range n)).prod)).sum

theorem sum_flatMap_int {α β : Type} (l : List α) (f : α → List β) (g : β → Int) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem permOn_eq_bijections (M : Nat → Nat → Int) (rows cols : List Nat) :
    permOn M rows cols =
      ((bijections rows cols.length).map (fun σ => (List.zipWith M σ cols).prod)).sum := by
  induction cols generalizing rows with
  | nil => simp [permOn, bijections]
  | cons j js ih =>
    simp only [permOn, List.length_cons, bijections, sum_flatMap_int]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [List.map_map, ih (rows.erase i)]
    have hmap :
        (bijections (rows.erase i) js.length).map
            ((fun σ => (List.zipWith M σ (j :: js)).prod) ∘ (fun p => i :: p)) =
        (bijections (rows.erase i) js.length).map
            (fun p => M i j * (List.zipWith M p js).prod) := by
      apply List.map_congr_left
      intro p _
      simp [List.zipWith_cons_cons, List.prod_cons]
    rw [hmap, sum_map_mul_left_int]

theorem perm_eq_permDirect (n : Nat) (M : Nat → Nat → Int) :
    perm n M = permDirect n M := by
  unfold perm permDirect
  have h := permOn_eq_bijections M (List.range n) (List.range n)
  simpa using h

theorem mem_bijections_iff (rows : List Nat) (hnd : rows.Nodup) (σ : List Nat) :
    σ ∈ bijections rows rows.length ↔ σ.Perm rows := by
  have haux : ∀ k (rs : List Nat), rs.length = k → rs.Nodup → ∀ s, s ∈ bijections rs k ↔ s.Perm rs := by
    intro k
    induction k with
    | zero =>
      intro rs hlen _ s
      have hrs : rs = [] := List.eq_nil_of_length_eq_zero hlen
      subst hrs
      simp [bijections, List.perm_nil]
    | succ k ih =>
      intro rs hlen hnd' s
      simp only [bijections, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨i, hi, p, hp, rfl⟩
        have hlen_e : (rs.erase i).length = k := by
          rw [List.length_erase_of_mem hi]; omega
        have hp' : p.Perm (rs.erase i) := (ih (rs.erase i) hlen_e (hnd'.erase i) p).mp hp
        exact (hp'.cons i).trans (List.perm_cons_erase hi).symm
      · intro hperm
        cases s with
        | nil =>
          have := hperm.length_eq
          simp at this
          omega
        | cons i p =>
          have hi : i ∈ rs := hperm.mem_iff.mp (by simp)
          have hlen_e : (rs.erase i).length = k := by
            rw [List.length_erase_of_mem hi]; omega
          have hp_perm : p.Perm (rs.erase i) := by
            have h1 : (i :: p).Perm (i :: rs.erase i) := hperm.trans (List.perm_cons_erase hi)
            exact (List.perm_cons i).mp h1
          exact ⟨i, hi, p, (ih (rs.erase i) hlen_e (hnd'.erase i) p).mpr hp_perm, rfl⟩
  exact haux rows.length rows rfl hnd σ

theorem nodup_flatMap_of {α β : Type} (l : List α) (f : α → List β)
    (hnd : ∀ a ∈ l, (f a).Nodup)
    (hdisj : List.Pairwise (fun a b => ∀ x, x ∈ f a → x ∉ f b) l) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.nodup_append]
    rw [List.pairwise_cons] at hdisj
    refine ⟨hnd a (by simp), ih (fun b hb => hnd b (by simp [hb])) hdisj.2, ?_⟩
    intro x hxa y hyb heq
    subst heq
    rw [List.mem_flatMap] at hyb
    rcases hyb with ⟨b, hb, hxb⟩
    exact hdisj.1 b hb x hxa hxb

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hab⟩
    exact hnd.1 (hf b a hab ▸ hb)

theorem bijections_nodup (rows : List Nat) (hnd : rows.Nodup) :
    (bijections rows rows.length).Nodup := by
  have haux : ∀ k (rs : List Nat), rs.length = k → rs.Nodup → (bijections rs k).Nodup := by
    intro k
    induction k with
    | zero =>
      intro rs _ _
      simp [bijections]
    | succ k ih =>
      intro rs hlen hnd'
      simp only [bijections]
      apply nodup_flatMap_of
      · intro i hi
        have hlen_e : (rs.erase i).length = k := by
          rw [List.length_erase_of_mem hi]; omega
        have hsub := ih (rs.erase i) hlen_e (hnd'.erase i)
        exact nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) hsub
      · apply List.Pairwise.imp _ hnd'
        intro a b hab x hxa hxb
        simp only [List.mem_map] at hxa hxb
        rcases hxa with ⟨p, _, rfl⟩
        rcases hxb with ⟨q, _, heq⟩
        exact hab (List.cons.inj heq).1.symm
  exact haux rows.length rows rfl hnd

/-! ### Row-Reversal Invariance & Sign Flip for `Krawtchouk` Permanent -/

theorem sum_perm_int {l₁ l₂ : List Int} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [List.sum_cons, ih]
  | swap a b t => simp [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem permOn_perm_rows (M : Nat → Nat → Int) (cols : List Nat) :
    ∀ {r₁ r₂ : List Nat}, r₁.Perm r₂ → permOn M r₁ cols = permOn M r₂ cols := by
  induction cols with
  | nil =>
    intro r₁ r₂ _
    rfl
  | cons j js ih =>
    intro r₁ r₂ hp
    simp only [permOn]
    have hmap :
        (r₁.map (fun i => M i j * permOn M (r₁.erase i) js)) =
        (r₁.map (fun i => M i j * permOn M (r₂.erase i) js)) := by
      apply List.map_congr_left
      intro i _
      rw [ih (hp.erase i)]
    rw [hmap]
    exact sum_perm_int (hp.map _)

theorem erase_map_of_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (l : List α) (a : α)
    (hinj : ∀ x ∈ l, f x = f a → x = a) :
    (l.map f).erase (f a) = (l.erase a).map f := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons]
    by_cases hxa : x = a
    · subst hxa
      simp [List.erase_cons_head]
    · have hfxa : f x ≠ f a := fun h => hxa (hinj x (by simp) h)
      rw [List.erase_cons_tail (by simp [hfxa]),
          List.erase_cons_tail (by simp [hxa]),
          List.map_cons, ih (fun y hy => hinj y (by simp [hy]))]

theorem permOn_K_flip (N : Nat) (cols : List Nat) (hcols : ∀ j ∈ cols, j ≤ N) :
    ∀ (rows : List Nat), (∀ i ∈ rows, i ≤ N) →
      permOn (K N) (rows.map (fun i => N - i)) cols =
        (cols.map (fun j => (-1 : Int) ^ j)).prod * permOn (K N) rows cols := by
  induction cols with
  | nil =>
    intro rows _
    simp [permOn]
  | cons j js ih =>
    intro rows hrows
    have hj : j ≤ N := hcols j (by simp)
    have hjs : ∀ j' ∈ js, j' ≤ N := fun j' hj' => hcols j' (by simp [hj'])
    simp only [permOn, List.map_cons, List.prod_cons, List.map_map]
    have hterm :
        rows.map ((fun i => K N i j * permOn (K N) ((rows.map (fun x => N - x)).erase i) js) ∘
            (fun i => N - i)) =
        rows.map (fun i =>
            ((-1 : Int) ^ j * (js.map (fun j' => (-1 : Int) ^ j')).prod) *
              (K N i j * permOn (K N) (rows.erase i) js)) := by
      apply List.map_congr_left
      intro i hi
      simp only [Function.comp_apply]
      have hiN : i ≤ N := hrows i hi
      have hinj : ∀ x ∈ rows, N - x = N - i → x = i := by
        intro x hx heq
        have hxN : x ≤ N := hrows x hx
        omega
      rw [erase_map_of_inj (fun x => N - x) rows i hinj]
      have hrows_e : ∀ x ∈ rows.erase i, x ≤ N := fun x hx => hrows x (List.mem_of_mem_erase hx)
      rw [flip N i j hiN hj, ih hjs (rows.erase i) hrows_e]
      grind
    rw [hterm, sum_map_mul_left_int]

theorem range_map_sub_eq_reverse (N : Nat) :
    (List.range (N + 1)).map (fun i => N - i) = (List.range (N + 1)).reverse := by
  apply List.ext_getElem
  · simp
  · intro idx h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_range]
    omega

theorem prod_neg_one_range (n : Nat) :
    ((List.range n).map (fun j => (-1 : Int) ^ j)).prod = (-1 : Int) ^ (n * (n - 1) / 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, prod_append_int, ih]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Int.mul_one]
    rw [← Int.pow_add]
    have hexp : n * (n - 1) / 2 + n = (n + 1) * n / 2 := by
      have hmul : (n + 1) * n = n * (n - 1) + 2 * n := by
        cases n with
        | zero => rfl
        | succ m => simp only [Nat.add_sub_cancel]; grind
      rw [hmul, Nat.add_mul_div_left _ _ (by omega)]
    rw [Nat.add_sub_cancel, hexp]

theorem neg_one_pow_odd (k : Nat) (hk : k % 2 = 1) : (-1 : Int) ^ k = -1 := by
  have hk2 : k = 2 * (k / 2) + 1 := by omega
  rw [hk2, Int.pow_add, Int.pow_mul]
  have hsq : ((-1 : Int) ^ 2) = 1 := by decide
  rw [hsq]
  have h1 : (1 : Int) ^ (k / 2) = 1 := by
    induction (k / 2) with
    | zero => rfl
    | succ m ih => rw [Int.pow_succ, ih]; simp
  rw [h1]
  decide

theorem perm_K_self_sign (n : Nat) (hn : 1 ≤ n) :
    perm n (K (n - 1)) = (-1 : Int) ^ (n * (n - 1) / 2) * perm n (K (n - 1)) := by
  unfold perm
  have hrev : (List.range n).Perm ((List.range n).map (fun i => (n - 1) - i)) := by
    cases n with
    | zero => omega
    | succ N =>
      simp only [Nat.add_sub_cancel]
      rw [range_map_sub_eq_reverse]
      exact (List.reverse_perm (List.range (N + 1))).symm
  have h1 := permOn_perm_rows (K (n - 1)) (List.range n) hrev
  have hbound : ∀ x ∈ List.range n, x ≤ n - 1 := by
    intro x hx
    rw [List.mem_range] at hx
    omega
  rw [permOn_K_flip (n - 1) (List.range n) hbound (List.range n) hbound, prod_neg_one_range] at h1
  exact h1

/-- Main Theorem (`⇐` direction of OEIS A397445):
For every `n ≡ 2` or `3 (mod 4)`, the permanent of the `n × n` Krawtchouk matrix is `0`. -/
theorem perm_zero_of_mod_four (n : Nat) (h : n % 4 = 2 ∨ n % 4 = 3) :
    perm n (K (n - 1)) = 0 := by
  have hn : 1 ≤ n := by omega
  have hodd : (n * (n - 1) / 2) % 2 = 1 := by
    rcases h with h2 | h3
    · have hq : n = 4 * (n / 4) + 2 := by omega
      have hprod : n * (n - 1) = 2 * (2 * ((n / 4) * (4 * (n / 4) + 3)) + 1) := by
        rw [hq]; grind
      rw [hprod, Nat.mul_div_cancel_left _ (by omega)]
      omega
    · have hq : n = 4 * (n / 4) + 3 := by omega
      have hprod : n * (n - 1) = 2 * (2 * ((n / 4) * (4 * (n / 4) + 5) + 1) + 1) := by
        rw [hq]; grind
      rw [hprod, Nat.mul_div_cancel_left _ (by omega)]
      omega
  have hsign := perm_K_self_sign n hn
  rw [neg_one_pow_odd _ hodd] at hsign
  omega

/-- Equivalent statement directly in terms of `permDirect` and `K_binom`. -/
theorem permDirect_K_binom_zero_of_mod_four (n : Nat) (h : n % 4 = 2 ∨ n % 4 = 3) :
    permDirect n (K_binom (n - 1)) = 0 := by
  have hfun : K_binom (n - 1) = K (n - 1) := by
    funext i j
    exact (K_eq_binomSum (n - 1) i j).symm
  rw [hfun, ← perm_eq_permDirect]
  exact perm_zero_of_mod_four n h

/-! ### Concrete OEIS Sanity Checks -/
theorem a1_eq : perm 1 (K 0) = 1 := by decide
theorem a2_eq : perm 2 (K 1) = 0 := by decide
theorem a3_eq : perm 3 (K 2) = 0 := by decide
theorem a4_eq : perm 4 (K 3) = 24 := by decide
theorem a5_eq : perm 5 (K 4) = 32 := by decide

#print axioms perm_zero_of_mod_four
#print axioms permDirect_K_binom_zero_of_mod_four
#print axioms K_eq_binomSum
#print axioms perm_eq_permDirect
#print axioms mem_bijections_iff
#print axioms bijections_nodup

end Krawtchouk
