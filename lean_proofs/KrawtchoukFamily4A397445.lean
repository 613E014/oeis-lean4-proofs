import KrawtchoukFamily3A397445

/-!
# OEIS A397445. Three dyadic blocks

For b = 2^h with h ≥ 2 the permanent of the order 7b Krawtchouk
matrix has exact 2-adic valuation 11b − 3. Removing powers of two
from the rows accounts for 4b. The remaining 7b − 3 comes from
the column blocks of lengths b, 2b and 4b.

The row reduction below also applies to a general order m b once
the valuations of Pascal row m − 1 are supplied.
-/
namespace Krawtchouk.More
set_option maxHeartbeats 3000000
open SRSTriangle (fact fact_pos)

/-- Split off the even factors in a factorial. -/
private theorem even_part (n : Nat) :
    ∃ u : Nat, u%2 = 1 ∧ fact (2*n) = 2^n * fact n * u := by
  induction n with
  | zero => exact ⟨1, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨u,hu,eu⟩ := ih
    refine ⟨(2*n+1)*u, ?_, ?_⟩
    · rw [Nat.mul_mod, hu]; omega
    · rw [show 2*(n+1) = 2*n+1+1 by omega, fact, fact, eu, fact, Nat.pow_succ]
      grind

private theorem split_part {m n : Nat} (h : m/2 = n) :
    ∃ u : Nat, u%2 = 1 ∧ fact m = 2^n * fact n * u := by
  obtain ⟨u,hu,eu⟩ := even_part n
  by_cases he : m = 2*n
  · exact ⟨u, hu, he.symm ▸ eu⟩
  · have ho : m = 2*n+1 := by omega
    subst m
    exact ⟨(2*n+1)*u, by rw [Nat.mul_mod,hu]; omega, by rw [fact,eu]; ac_rfl⟩

/-- In a Pascal row of odd index, both children have their parent's valuation. -/
private theorem odd_pascal {n i p : Nat} (hi : i ≤ 2*n+1)
    (v : Exact (binom n (i/2) : Int) p) : Exact (binom (2*n+1) i : Int) p := by
  obtain ⟨u,ou,eu⟩ := split_part (show (2*n+1)/2 = n by omega)
  obtain ⟨s,os,es⟩ := split_part (show i/2 = i/2 from rfl)
  obtain ⟨t,ot,et⟩ := split_part (show (2*n+1-i)/2 = n-i/2 by omega)
  have h := bf _ _ hi
  rw [eu, es, et, ← bf n (i/2) (by omega)] at h
  have eq : (s*t) * binom (2*n+1) i = u * binom n (i/2) := by
    have pos : 0 < 2^n * (fact (i/2) * fact (n-i/2)) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (fact_pos _) (fact_pos _))
    apply Nat.eq_of_mul_eq_mul_left pos
    calc
      _ = binom (2*n+1) i * (2^(i/2)*fact (i/2)*s * (2^(n-i/2)*fact (n-i/2)*t)) := by
        rw [show 2^n = 2^(i/2)*2^(n-i/2) by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]]
        ac_rfl
      _ = _ := h.trans (by ac_rfl)
  have ost : s*t%2 = 1 := by rw [Nat.mul_mod, os, ot]
  exact transfer (s*t : Nat) u _ _ (by omega) (by omega)
    (by rw [← Int.natCast_mul, ← Int.natCast_mul, eq]) p v

/-- A block of 2^h consecutive indices shares a single valuation. -/
theorem dyadic_pascal {m b h i q p : Nat} (e : b = 2^h)
    (lo : q*b ≤ i) (hi : i < (q+1)*b) (lt : q < m)
    (v : Exact (binom (m-1) q : Int) p) : Exact (binom (m*b-1) i : Int) p := by
  subst b
  induction h generalizing i with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one] at lo hi ⊢
    rwa [show i = q by omega]
  | succ h ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at lo hi ⊢
    have l : (q+1)*2^h ≤ m*2^h := Nat.mul_le_mul_right _ lt
    have hp : 0 < m*2^h := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
    rw [show m*2^h*2-1 = 2*(m*2^h-1)+1 by omega]
    exact odd_pascal (by omega) (ih (i := i/2) (by omega) (by omega))

private theorem range_split (t u : Nat) :
    List.range (t+u) = List.range t ++ cols u t := by
  unfold cols
  induction u with
  | zero => simp
  | succ u ih => rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ]; simp

private theorem block_sum (p : Nat → Nat) (b m : Nat) (hb : 0 < b) :
    ((List.range (m*b)).map (fun i => p (i/b))).sum = ((List.range m).map p).sum * b := by
  induction m with
  | zero => simp
  | succ m ih =>
    have unit (q : Nat) (hq : q ≤ b) :
        ((cols q (m*b)).map (fun i => p (i/b))).sum = p m*q := by
      unfold cols
      induction q with
      | zero => simp
      | succ q h =>
        have d : (m*b+q)/b = m := by
          have lo := (Nat.le_div_iff_mul_le hb).2 (Nat.le_add_right (m*b) q)
          have hi : (m*b+q)/b < m+1 :=
            (Nat.div_lt_iff_lt_mul hb).2 (by rw [Nat.succ_mul]; omega)
          omega
        rw [List.range_succ, List.map_append, List.map_append, List.sum_append, h (by omega)]
        simp [d, Nat.mul_succ]
    rw [Nat.succ_mul, range_split, List.map_append, List.sum_append, ih, unit b (by omega)]
    conv => rhs; rw [List.range_succ]
    simp [Nat.add_mul]

private theorem product_pow (p : Nat → Nat) (l : List Nat) :
    (l.map (fun i => (2 : Int)^(p i))).prod = 2^(l.map p).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih, Int.pow_add]

/-- Factor all rows at once. The bound on b ensures the odd prefix
of Pascal row m b − 1 suffices for every call to normalized_row. -/
theorem dyadic_row_reduction {m b h : Nat} (e : b = 2^h) (hm : 0 < m)
    (p : Nat → Nat) (val : ∀ q, q < m → Exact (binom (m-1) q : Int) (p q))
    (gap : ∀ q, q < m → 2*p q + 2 ≤ b) :
    ∃ M : Mat, (∀ i, Nice (m*b) (M i) i) ∧
      perm (m*b) (K (m*b-1)) = 2^(((List.range m).map p).sum * b) * perm (m*b) M := by
  have hb : 0 < b := e.symm ▸ Nat.pow_pos (by decide)
  have hn : b ≤ m*b := Nat.le_mul_of_pos_left _ hm
  have prefixOdd (k : Nat) (hk : k < b) : binom (m*b-1) k % 2 = 1 := by
    obtain ⟨z,hz⟩ := dyadic_pascal (q := 0) (p := 0) e (by simp) (by simpa using hk) hm
      (by rw [binom]; exact ⟨0,rfl⟩)
    rw [Int.pow_zero, Int.one_mul] at hz
    omega
  have chooseRow (i : Nat) : ∃ f, Nice (m*b) f i ∧
      (i < m*b → ∀ j, j < m*b → K (m*b-1) i j = 2^(p (i/b))*f j) := by
    by_cases hi : i < m*b
    · have hq := (Nat.div_lt_iff_lt_mul hb).mpr hi
      have hp := gap _ hq
      have v := dyadic_pascal e (Nat.div_mul_le_self i b)
        ((Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)) hq (val _ hq)
      obtain ⟨f,a,c⟩ := normalized_row (by omega) (by omega) v
        (fun k hk => prefixOdd k (by omega))
      rw [Nat.sub_add_cancel (by omega)] at a
      exact ⟨f,a,fun _ j hj => c j (by omega)⟩
    · refine ⟨fun j => 1+2*(i:Int)*j, ⟨fun _ => i, ⟨?_,?_⟩,by simp,rfl⟩,fun h => (hi h).elim⟩
      · intro a j _; simp
      · intro j _; simp; grind
  let M : Mat := fun i => Classical.choose (chooseRow i)
  have spec (i : Nat) := Classical.choose_spec (chooseRow i)
  refine ⟨M,fun i => (spec i).1,?_⟩
  have nd : (List.range (m*b)).Nodup := List.nodup_range
  unfold perm
  rw [transposed (K _) _ _ nd nd rfl, transposed M _ _ nd nd rfl,
      ← block_sum p _ _ hb, ← product_pow, ← scaleCol]
  apply congrP
  intro i hi j hj
  exact (spec j).2 (List.mem_range.mp hj) i (List.mem_range.mp hi)

/-! ## Joining an arbitrary binary expansion -/

/-- Number of ones in the binary expansion. -/
def ones : Nat → Nat
  | 0 => 0
  | m+1 => ones ((m+1)/2) + (m+1)%2

private theorem ones_le (m : Nat) : ones m ≤ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => simp [ones]
    | succ m =>
      rw [ones]
      have := ih ((m+1)/2) (by omega)
      omega

private theorem split_cols (b c t : Nat) :
    cols (b+c) t = cols b t ++ cols c (t+b) := by
  unfold cols
  rw [range_split, List.map_append]
  simp [cols, List.map_map, Function.comp_def, Nat.add_assoc]

private theorem odd_join (r h : Nat) :
    binom (2^h + r*(2*2^h)) (2^h) % 2 = 1 := by
  induction h with
  | zero => rw [Nat.pow_zero,bOne]; omega
  | succ h ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul,
        Nat.mul_comm _ 2, Nat.mul_comm (2^h) 2]
    rw [← Nat.mul_assoc] at ih
    exact (binPair _ _).1.trans ih

/-- At a zero bit, double the block size. At a one bit, remove a block
and join it to the recursively produced larger blocks. -/
private theorem binary_blocks {n : Nat} {M : Mat} (nice : ∀ i, Nice n (M i) i)
    (m h b t : Nat) (hm : 0 < m) (e : b = 2^h) (hb : 4 ≤ b) (ht : t+m*b ≤ n) :
    ∃ f, J M (cols (m*b) t) = sm (2^(m*b-ones m)) f ∧ near f (W (m*b)) := by
  induction m using Nat.strongRecOn generalizing h b t with
  | ind m ih =>
    by_cases small : m = 1
    · subst m
      rw [Nat.one_mul, show ones 1 = 1 by decide +kernel]
      exact genBlock nice h b t e hb (by omega)
    let r := m/2
    have hr : 0 < r := by unfold r; omega
    have hr' : r < m := by unfold r; omega
    have e' : 2*b = 2^(h+1) := by rw [e, Nat.pow_succ']
    have ow : ones m = ones r + m%2 := by
      cases m with
      | zero => omega
      | succ m => rw [ones]
    have d : m = 2*r ∨ m = 2*r+1 := by unfold r; omega
    rcases d with d|d
    · have eq : m*b = r*(2*b) := by rw [d]; ac_rfl
      rw [eq, show ones m = ones r by omega]
      exact ih r hr' (h+1) (2*b) t hr e' (by omega) (by omega)
    · have eq : m*b = b+r*(2*b) := by rw [d]; grind
      have hro : ones r ≤ r*(2*b) :=
        Nat.le_trans (ones_le r) (Nat.le_mul_of_pos_right _ (by omega))
      have high : 1 ≤ r*(2*b) := Nat.mul_pos hr (by omega)
      have odd : binom (b+r*(2*b)) b % 2 = 1 := by rw [e]; exact odd_join _ _
      obtain ⟨f,pf,af⟩ := genBlock nice h b t e hb (by omega)
      obtain ⟨g,pg,ag⟩ := ih r hr' (h+1) (2*b) (t+b) hr e' (by omega) (by omega)
      rw [eq, split_cols, concat, pf, pg, smL, smR]
      refine ⟨f ⊛ g, ?_, joined (by omega) high odd af ag⟩
      funext l
      simp only [sm, ← Int.mul_assoc, ← Int.pow_add]
      rw [show (b-1)+(r*(2*b)-ones r) = b+r*(2*b)-ones m by omega]

private theorem even_index_sum (n : Nat) (h : n%4 = 0) : (List.range n).sum%2 = 0 := by
  have aux (q : Nat) : (List.range (4*q)).sum%2 = 0 := by
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [show 4*(q+1) = 4*q+1+1+1+1 by omega, List.range_succ,
          List.range_succ, List.range_succ, List.range_succ]
      simp only [List.sum_append, List.sum_singleton]
      omega
  rw [show n = 4*(n/4) by omega]
  exact aux _

/-- The valuation contributed by the normalized matrix is its order
minus the number of dyadic column blocks. -/
theorem binary_normalized {m b h : Nat} {M : Mat} (hm : 0 < m)
    (e : b = 2^h) (hb : 4 ≤ b) (nice : ∀ i, Nice (m*b) (M i) i) :
    Exact (perm (m*b) M) (m*b-ones m) := by
  have pos : 1 ≤ m*b := Nat.mul_pos hm (by omega)
  have h2 : 2 ≤ h := by
    by_cases z : h = 0
    · rw [z] at e; simp at e; omega
    by_cases u : h = 1
    · rw [u] at e; simp at e; omega
    omega
  have ev : b%4 = 0 := by
    rw [e]
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 h2)
  let l := List.range (m*b)
  have even : l.sum%2 = 0 := even_index_sum _ (by rw [Nat.mul_mod, ev]; simp)
  obtain ⟨f,pf,z,hz⟩ := binary_blocks nice m h b 0 hm e hb (by omega)
  have odd : f l = 2*((l.sum:Int)/2 + z l)+1 := by
    rw [hz]
    simp only [add, sm, model _ pos, show l.length=m*b from List.length_range, ite_true]
    omega
  refine ⟨(l.sum:Int)/2 + z l, ?_⟩
  rw [show cols (m*b) 0 = List.range (m*b) by simp [cols]] at pf
  unfold perm
  rw [← permJ _ _ _ List.nodup_range rfl, pf]
  change (2:Int)^(m*b-ones m) * f l = _
  rw [odd]

/-- A finite test on Pascal row m−1 certifies exact valuations for
all dimensions m·2^h above an explicit threshold. -/
theorem dyadic_valuation {m b h : Nat} (e : b = 2^h) (hm : 0 < m) (hb : 4 ≤ b)
    (p : Nat → Nat) (val : ∀ q, q < m → Exact (binom (m-1) q : Int) (p q))
    (gap : ∀ q, q < m → 2*p q + 2 ≤ b) :
    Exact (perm (m*b) (K (m*b-1))) ((((List.range m).map p).sum + m)*b - ones m) := by
  obtain ⟨M, nice, recov⟩ := dyadic_row_reduction e hm p val gap
  obtain ⟨z, hz⟩ := binary_normalized hm e hb nice
  have lim : ones m ≤ m*b := Nat.le_trans (ones_le m) (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨z, ?_⟩
  rw [recov, hz, ← Int.mul_assoc, ← Int.pow_add, Nat.add_mul, Nat.add_sub_assoc lim]

/-! ## The three-bit family -/

/-- Valuations of 1, 6, 15, 20, 15, 6, 1 in Pascal row 6. -/
private def sevenLevel (q : Nat) : Nat :=
  if q = 3 then 2 else q%2

private theorem seven_val (q : Nat) (hq : q < 7) :
    Exact (binom (7-1) q : Int) (sevenLevel q) := by
  have cases7 : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=6 := by omega
  rcases cases7 with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩

/-! For h = 2 the general prefix condition falls short. Here we check
the row differences themselves, without evaluating a permanent. -/
private def scale28 (i : Nat) : Int := 2^(sevenLevel (i/4))

private def M28 (i j : Nat) : Int :=
  if i < 28 then K 27 i j / scale28 i else 1 + 2*(i:Int)*j

private def delta28 (i j : Nat) : Int := (M28 i (j+1) - M28 i j)/2

private def test28 (i : Nat) : Bool :=
  M28 i 0 % 2 == 1 && delta28 i 0 % 2 == (i:Int)%2 &&
  (List.range 28).all (fun j => scale28 i * M28 i j == K 27 i j) &&
  (List.range 27).all (fun j => M28 i (j+1) - M28 i j == 2 * delta28 i j) &&
  (List.range 5).all (fun a => (List.range (27-2^a)).all (fun j =>
    (delta28 i (j+2^a) - delta28 i j) % (2:Int)^(a+1) == 0))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem checked28 (i : Nat) (hi : i < 28) : test28 i := by
  have h : (List.range 28).all test28 := by decide +kernel
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

private theorem nice28 (i : Nat) : Nice 28 (M28 i) i := by
  by_cases hi : i < 28
  · have t := checked28 i hi
    simp only [test28, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at t
    refine ⟨delta28 i, ⟨?_, fun j hj => t.1.2 _ (by omega)⟩, t.1.1.1.1, t.1.1.1.2⟩
    intro a j hj
    have u : a < 5 := by
      by_cases e : 5 ≤ a
      · have : 32 ≤ 2^a := Nat.pow_le_pow_right (n := 2) (i := 5) (by decide) e
        omega
      omega
    exact Int.dvd_of_emod_eq_zero (t.2 a u j (by omega))
  · refine ⟨fun _ => i, ⟨?_,?_⟩, by simp [M28,hi],rfl⟩
    · intro a j _; simp
    · intro j _; simp [M28,hi]; grind

theorem valuation28 : Exact (perm 28 (K 27)) 41 := by
  have recov : perm 28 (K 27) = 2^16*perm 28 M28 := by
    have eq : ((List.range 28).map scale28).prod = 2^16 := by decide +kernel
    have nd : (List.range 28).Nodup := List.nodup_range
    unfold perm
    rw [transposed (K _) _ _ nd nd rfl, transposed M28 _ _ nd nd rfl, ← eq, ← scaleCol]
    apply congrP
    intro i hi j hj
    have t := checked28 j (List.mem_range.mp hj)
    simp only [test28, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at t
    exact (t.1.1.2 i (List.mem_range.mp hi)).symm
  have v := binary_normalized (m:=7) (h:=2) (b:=4) (by decide) rfl (by decide) nice28
  rw [show 7*4 - ones 7 = 25 by decide +kernel] at v
  obtain ⟨z,hz⟩ := v
  change perm 28 M28 = 2^25*(2*z+1) at hz
  exact ⟨z,by rw [recov,hz,← Int.mul_assoc,← Int.pow_add]⟩

end Krawtchouk.More

namespace Krawtchouk

/-- The fourth infinite nonvanishing family. Its row and column
contributions to the valuation are 4·2^h and 7·2^h−3 respectively. -/
theorem sevenPowerValuation (h : Nat) (hh : 2 ≤ h) :
    Exact (perm (7*2^h) (K (7*2^h-1))) (11*2^h-3) := by
  by_cases e : h = 2
  · subst h; exact More.valuation28
  have hb : 8 ≤ 2^h := Nat.pow_le_pow_right (n := 2) (i := 3) (by decide) (by omega)
  have gap (q : Nat) (_ : q < 7) : 2*More.sevenLevel q + 2 ≤ 2^h := by
    unfold More.sevenLevel
    split <;> omega
  have v := More.dyadic_valuation (h := h) (m := 7) rfl (by decide) (by omega)
    More.sevenLevel More.seven_val gap
  rw [show ((List.range 7).map More.sevenLevel).sum + 7 = 11 by decide +kernel,
      show More.ones 7 = 3 by decide +kernel] at v
  exact v

theorem sevenPowerNonzero (h : Nat) (hh : 2 ≤ h) :
    perm (7*2^h) (K (7*2^h-1)) ≠ 0 := by
  obtain ⟨z,hz⟩ := sevenPowerValuation h hh
  rw [hz]
  exact Int.mul_ne_zero (Int.ne_of_gt (Int.pow_pos (by decide))) (by omega)

end Krawtchouk

#print axioms Krawtchouk.More.dyadic_pascal
#print axioms Krawtchouk.More.dyadic_row_reduction
#print axioms Krawtchouk.More.binary_normalized
#print axioms Krawtchouk.More.dyadic_valuation
#print axioms Krawtchouk.More.valuation28
#print axioms Krawtchouk.sevenPowerValuation
#print axioms Krawtchouk.sevenPowerNonzero
