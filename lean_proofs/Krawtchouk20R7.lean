import Krawtchouk44R6

/-!
# The 4 + 16 block moments in order 20

For a half-block of size s, let Δf(j) = f(s+j) - f(j). The row test
checks that Δf pairs to zero modulo 4s against any odd sequence affine
modulo 4 with even slope. This condition survives products since the test
sequences are closed under multiplication and shifts. Pairing with the
constant 1 then gives the required doubling law for block moments.
-/

namespace Krawtchouk.More
namespace Twenty

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

def Aff (n : Nat) (f : Nat → Int) (i : Nat) : Prop :=
  f 0 % 2 = 1 ∧ ∀ j < n, 4 ∣ f j - f 0 - 2*(i:Int)*j

def diff (s : Nat) (f : Nat → Int) (j : Nat) := f (s+j) - f j

def Orth (s : Nat) (f : Nat → Int) : Prop :=
  ∀ (g : Nat → Int) (i : Nat), Aff s g i →
    4*(s:Int) ∣ S (fun j => g j * diff s f j) s

def Good (n : Nat) (f : Nat → Int) (i : Nat) : Prop :=
  Aff n f i ∧ ∀ s ∈ [2,4,8], s+s ≤ n → Orth s f

variable {n s i k : Nat} {f g : Nat → Int}

private theorem affMul (a : Aff n f i) (b : Aff n g k) :
    Aff n (fun j => f j * g j) (i+k) := by
  obtain ⟨u,fa⟩ : ∃ u, f 0 = 1 + 2*u := ⟨f 0 / 2, by have := a.1; omega⟩
  obtain ⟨v,gb⟩ : ∃ v, g 0 = 1 + 2*v := ⟨g 0 / 2, by have := b.1; omega⟩
  refine ⟨by dsimp; rw [Int.mul_emod, a.1, b.1]; decide, ?_⟩
  intro j hj
  obtain ⟨x, hx⟩ := a.2 j hj
  obtain ⟨y, hy⟩ := b.2 j hj
  have fx : f j = f 0 + 2*((i:Int)*j+2*x) := by grind
  have gy : g j = g 0 + 2*((k:Int)*j+2*y) := by grind
  refine ⟨x+y+u*((k:Int)*j+2*y)+v*((i:Int)*j+2*x)+
    ((i:Int)*j+2*x)*((k:Int)*j+2*y), ?_⟩
  dsimp
  rw [fx, gy, fa, gb]
  grind

private theorem affShift (a : Aff n f i) (t : Nat) (ht : t < n) (bound : t+s ≤ n) :
    Aff s (fun j => f (t+j)) i := by
  obtain ⟨x,hx⟩ := a.2 t ht
  simp only [Aff, Nat.add_zero]
  constructor
  · have := a.1
    rw [Int.mul_assoc] at hx
    omega
  · intro j hj
    obtain ⟨y,hy⟩ := a.2 (t+j) (by omega)
    exact ⟨y-x, by grind⟩

private theorem affOne (n : Nat) : Aff n (fun _ => 1) 0 := by
  simp [Aff]

private theorem sumAdd (a b : Nat → Int) (u : Nat) :
    S (fun j => a j + b j) u = S a u + S b u := by
  induction u with
  | zero => simp [S]
  | succ u ih => rw [stepS, stepS a, stepS b, ih]; omega

private theorem sumScale (x : Int) (a : Nat → Int) (u : Nat) :
    S (fun j => x * a j) u = x * S a u := by
  induction u with
  | zero => simp [S]
  | succ u ih => rw [stepS, stepS a, ih, Int.mul_add]

private theorem sumSub (a b : Nat → Int) (u : Nat) :
    S (fun j => a j - b j) u = S a u - S b u := by
  induction u with
  | zero => simp [S]
  | succ u ih => rw [stepS, stepS a, stepS b, ih]; omega

private theorem sumZero (u : Nat) : S (fun _ => 0) u = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => rw [stepS, ih]; rfl

private theorem orthTest
    (pt : ∀ j < s, (s:Int) ∣ diff s f j)
    (h₀ : 4*(s:Int) ∣ S (diff s f) s)
    (h₁ : 2*(s:Int) ∣ S (fun j => (j:Int) * diff s f j) s) :
    Orth s f := by
  intro g i hg
  obtain ⟨a,ha⟩ := h₀
  obtain ⟨b,hb⟩ := h₁
  obtain ⟨c,hc⟩ := sumDiff (fun j => g j * diff s f j)
    (fun j => g 0 * diff s f j + 2*(i:Int)*((j:Int)*diff s f j)) s (4*s) (by
      intro j hj
      obtain ⟨x,hx⟩ := pt j hj
      obtain ⟨y,hy⟩ := hg.2 j hj
      exact ⟨x*y, by rw [hx]; grind⟩)
  rw [sumAdd, sumScale, sumScale, ha, hb] at hc
  exact ⟨c+g 0*a+(i:Int)*b, by grind⟩

private theorem goodMul (a : Good n f i) (b : Good n g k) :
    Good n (fun j => f j * g j) (i+k) := by
  refine ⟨affMul a.1 b.1, ?_⟩
  intro s hs h t r ht
  have pos : 0 < s := by simp at hs; omega
  have fa : Aff s f i := ⟨a.1.1, fun j hj => a.1.2 j (by omega)⟩
  have gb : Aff s (fun j => g (s+j)) k := affShift b.1 s (by omega) h
  have eq : (fun j => t j * diff s (fun l => f l * g l) j) =
      (fun j => t j * g (s+j) * diff s f j + t j * f j * diff s g j) := by
    funext j
    unfold diff
    grind
  rw [eq, sumAdd]
  exact Int.dvd_add (a.2 s hs h _ _ (affMul ht gb)) (b.2 s hs h _ _ (affMul ht fa))

private theorem goodOne (n : Nat) : Good n (fun _ => 1) 0 := by
  refine ⟨affOne n, ?_⟩
  intro s _ _ t r _
  simp [diff, sumZero]

private theorem double (hs : Orth s f) :
    4*(s:Int) ∣ S f (s+s) - 2*S f s := by
  have h := hs _ _ (affOne s)
  simp only [Int.one_mul, diff] at h
  rw [sumSub] at h
  rw [shiftS, show S f s + S (fun j => f (s+j)) s - 2*S f s =
    S (fun j => f (s+j)) s - S f s by omega]
  exact h

private theorem momentStep {s : Nat} (hs : Orth s f)
    (h : ∃ z : Int, S f s = (s:Int)*(1+(i:Int)+2*z)) :
    ∃ z : Int, S f (s+s) = ((s+s:Nat):Int)*(1+(i:Int)+2*z) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨y,hy⟩ := double hs
  exact ⟨z+y, by grind⟩

private theorem firstFour (hn : 4 ≤ n) (a : Good n f i) :
    ∃ z : Int, S f 4 = 2^2*(1+(i:Int)+2*z) := by
  apply momentStep (a.2 2 (by simp) (by omega))
  obtain ⟨x,hx⟩ := a.1.2 1 (by omega)
  have := a.1.1
  refine ⟨x+f 0/2, ?_⟩
  simp only [Int.ofNat_one, Int.mul_one] at hx
  rw [stepS, stepS]
  have z : S f 0 = 0 := rfl
  omega

private theorem firstSixteen (a : Good 16 f i) :
    ∃ z : Int, S f 16 = 2^4*(1+(i:Int)+2*z) :=
  momentStep (a.2 8 (by simp) (by decide))
    (momentStep (a.2 4 (by simp) (by decide)) (firstFour (by decide) a))

/-! ## A finite check of 20 rows and the two blocks -/

def scale (i : Nat) : Int :=
  if i < 4 ∨ 16 ≤ i then 1 else if 8 ≤ i ∧ i < 12 then 2 else 4

def normalized (i j : Nat) : Int := K 19 i j / scale i

/-- Extend the normalized matrix periodically to cover arbitrary lists of row indices. -/
def M : Mat := fun i j => normalized (i%20) j

def testBlock (n i : Nat) (f : Nat → Int) : Bool :=
  f 0 % 2 == 1 &&
  (List.range n).all (fun j => (f j - f 0 - 2*(i:Int)*j) % 4 == 0) &&
  [2,4,8].all (fun s =>
    if s+s ≤ n then
      (List.range s).all (fun j => diff s f j % (s:Int) == 0) &&
      S (diff s f) s % (4*(s:Int)) == 0 &&
      S (fun j => (j:Int)*diff s f j) s % (2*(s:Int)) == 0
    else true)

private theorem testGood (h : testBlock n i f) : Good n f i := by
  simp only [testBlock, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨⟨h.1.1, fun j hj => Int.dvd_of_emod_eq_zero (h.1.2 j hj)⟩, ?_⟩
  intro s hs bound
  have a := h.2 s hs
  rw [ite_eq_left bound] at a
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at a
  exact orthTest (fun j hj => Int.dvd_of_emod_eq_zero (a.1.1 j hj))
    (Int.dvd_of_emod_eq_zero a.1.2) (Int.dvd_of_emod_eq_zero a.2)

def testRow (i : Nat) : Bool :=
  (List.range 20).all (fun j => scale i * normalized i j == K 19 i j) &&
  testBlock 4 i (fun j => normalized i (0+j)) &&
  testBlock 16 i (fun j => normalized i (4+j))

theorem checked (i : Nat) (hi : i < 20) : testRow i := by
  have h : (List.range 20).all testRow := by decide +kernel
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

private theorem extend (h : Good n f (i%20)) : Good n f i := by
  refine ⟨⟨h.1.1, ?_⟩, h.2⟩
  intro j hj
  obtain ⟨x,hx⟩ := h.1.2 j hj
  have e : (i:Int) = ((i%20:Nat):Int) + 20*((i/20:Nat):Int) := by omega
  exact ⟨x-10*((i/20:Nat):Int)*j, by rw [e]; grind⟩

theorem rows (i : Nat) :
    Good 4 (fun j => M i (0+j)) i ∧ Good 16 (fun j => M i (4+j)) i := by
  have h := checked (i%20) (by omega)
  simp only [testRow, Bool.and_eq_true] at h
  exact ⟨extend (testGood h.1.2), extend (testGood h.2)⟩

theorem recover : perm 20 (K 19) = 2^20*perm 20 M := by
  have eq : ((List.range 20).map scale).prod = 2^20 := by decide +kernel
  have nd : (List.range 20).Nodup := List.nodup_range
  unfold perm
  rw [transposed (K _) _ _ nd nd rfl, transposed M _ _ nd nd rfl, ←eq, ←scaleCol]
  apply congrP
  intro i hi j hj
  have bound := List.mem_range.mp hj
  have h := checked j bound
  simp only [testRow, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have a := (h.1.1 i (List.mem_range.mp hi)).symm
  simpa only [M, Nat.mod_eq_of_lt bound] using a

private theorem wtGood (t : Nat) (hr : ∀ i, Good n (fun j => M i (t+j)) i) (l : List Nat) :
    Good n (fun j => wt M l (t+j)) l.sum := by
  induction l with
  | nil => simpa [wt] using goodOne n
  | cons i l ih =>
    simpa only [wt, List.sum_cons, List.map_cons, List.prod_cons] using goodMul (hr i) ih

end Twenty

open Twenty in
theorem twentyBlocks : ∃ A : Mat, perm 20 (K 19) = 2^20*perm 20 A ∧
    (∀ l, ∃ z : Int, moment A (cols 4 0) l = 2^2*(1+(l.sum:Int)+2*z)) ∧
    (∀ l, ∃ z : Int, moment A (cols 16 4) l = 2^4*(1+(l.sum:Int)+2*z)) := by
  refine ⟨Twenty.M, Twenty.recover, ?_, ?_⟩
  · intro l
    unfold moment cols
    rw [List.map_map]
    exact firstFour (by decide : 4 ≤ 4) (wtGood 0 (fun i => (rows i).1) l)
  · intro l
    unfold moment cols
    rw [List.map_map]
    exact firstSixteen (wtGood 4 (fun i => (rows i).2) l)

end Krawtchouk.More
#print axioms Krawtchouk.More.Twenty.checked
#print axioms Krawtchouk.More.Twenty.rows
#print axioms Krawtchouk.More.Twenty.recover
#print axioms Krawtchouk.More.twentyBlocks
