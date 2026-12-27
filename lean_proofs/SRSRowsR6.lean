import SRSTriangleConj1A384704
namespace SRSTriangle
set_option maxHeartbeats 10000000
set_option maxRecDepth 6000

theorem gapsLower {S n x : Nat} {l : List Nat} (h : 4≤S)
 (sorted : (x::l).Pairwise (· < ·)) (ub : ∀ y ∈ x::l, y≤n) :
 x*4^countShiftGaps S (x::l) ≤ n := by
 induction l generalizing x with
 | nil => simpa [countShiftGaps] using ub x (by simp)
 | cons y r ih =>
  rw [List.pairwise_cons] at sorted
  have t := ih sorted.2 (fun z hz => ub z (List.mem_cons_of_mem _ hz))
  have u := sorted.1 y (by simp)
  rw [countShiftGaps];split
  · rw [Nat.pow_add,Nat.pow_one,←Nat.mul_assoc]
    have := Nat.mul_le_mul_right x h
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : x*4≤y)) t
  · rw [Nat.zero_add]; exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt u)) t

theorem evenSize {i j k : Nat} (g : IsMinT i j k) (e : k%2=0) :
 2*4^(j-1)≤k := by
 obtain ⟨p,_,h,_⟩ := g
 obtain ⟨eq,o⟩ := oddPart_spec k p
 have q : 1≤oddPart k := by omega
 have a := srs_miracle_formula (v2 k) _ o q
 rw [eq,h,Nat.pow_succ] at a
 have b : 2≤2^v2 k := by
  have r := Nat.pow_pos (a:=2) (n:=v2 k) (by decide)
  by_cases t : 2^v2 k=1
  · rw [t,Nat.one_mul] at eq;omega
  omega
 have st := divisors_strictly_sorted (oddPart k)
 have u (y) (hy : y∈divisors (oddPart k)) : 1≤y ∧ y≤oddPart k :=
  ⟨((mem_divisors_iff q).mp hy).1,Nat.le_of_dvd q ((mem_divisors_iff q).mp hy).2⟩
 have w := (mem_divisors_iff q).mpr ⟨q,Nat.dvd_refl _⟩
 cases d : divisors (oddPart k) with
 | nil => rw [d] at w;contradiction
 | cons x l =>
  rw [d] at u st a
  have z := gapsLower (show 4≤2^v2 k*2 by omega) st (fun y hy => (u y hy).2)
  have r := Nat.le_mul_of_pos_left (4^countShiftGaps (2^v2 k*2) (x::l)) (u x (by simp)).1
  have hi := Nat.mul_le_mul_right (oddPart k) b
  rw [a,Nat.add_sub_cancel_left]; omega

theorem row8_odd {j k : Nat} (g : IsMinT 8 j k) (hj : 3≤j) : k%2=1 := by
 by_cases e : k%2=0
 · have := obstruction g e
   have b := evenSize g e
   have u := g.2.2.2
   have z : j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
   rcases z with rfl|rfl|rfl|rfl|rfl
   · exact third (by decide) g
   · have := u 105 (by decide) (by decide +kernel) (by decide +kernel); omega
   · have := u 165 (by decide) (by decide +kernel) (by decide +kernel); omega
   · have := u 189 (by decide) (by decide +kernel) (by decide +kernel); omega
   · have := u 357 (by decide) (by decide +kernel) (by decide +kernel); omega
 omega

def badNine (i : Nat) := decide (oddDivCount (2*i)=9 ∧ srsParts (2*i)=5)
theorem noSmallNine (i : Nat) (h : i<613) : badNine i=false := by
 have c : (List.range 613).all (fun t => !badNine t) := by decide +kernel
 have := List.all_eq_true.mp c _ (List.mem_range.mpr h)
 simpa using this

theorem row9_odd {j k : Nat} (g : IsMinT 9 j k) (hj : 3≤j) : k%2=1 := by
 by_cases e : k%2=0
 · have := obstruction g e
   have b := evenSize g e
   have u := g.2.2.2
   have v := srs_odd_of_odd_div_count k g.1 (by rw [g.2.1])
   rw [g.2.2.1] at v
   have z : j=3 ∨ j=5 ∨ j=7 := by omega
   rcases z with rfl|rfl|rfl
   · exact third (by decide) g
   · have := u 1225 (by decide) (by decide +kernel) (by decide +kernel)
     have w := noSmallNine (k/2) (by omega)
     simp [badNine,show 2*(k/2)=k by omega,g.2.1,g.2.2.1] at w
   · have := u 441 (by decide) (by decide +kernel) (by decide +kernel);omega
 omega
end SRSTriangle
#print axioms SRSTriangle.evenSize
#print axioms SRSTriangle.row8_odd
#print axioms SRSTriangle.row9_odd


