import SRSTriangleA384704
namespace ArithDeriv
open SRSTriangle

-- A prime factorization is stored with multiplicities, in arbitrary order.
def derivative : List Nat → Nat
| [] => 0
| p::t => t.prod+p*derivative t
def L : List Nat → Nat
| [] => 0
| p::t => prodPrimesLe 1 (p-1)+L t

theorem obstruction (l : List Nat) (p : Nat) (pr : IsPrime p) (f : ∀ q ∈ l, IsPrime q) (d : p*p ∣ l.prod) :
 p ∣ derivative l := by
 induction l with
 | nil =>
  have h := Nat.le_of_dvd (by decide : 0 < ([] : List Nat).prod) d
  have := Nat.mul_le_mul pr.1 pr.1
  simp at h; omega
 | cons q t ih =>
  rw [List.prod_cons] at d
  rw [derivative]
  by_cases h : p ∣ q
  · have eq : p=q := by have := (f q (by simp)).2 p h; have := pr.1; omega
    subst q
    exact Nat.dvd_add (Nat.dvd_of_mul_dvd_mul_left (by have := pr.1; omega) d) (Nat.dvd_mul_right _ _)
  · have e : Nat.Coprime p q := by
     unfold Nat.Coprime
     rcases pr.2 _ (Nat.gcd_dvd_left p q) with u|u
     · exact u
     · exact absurd (u ▸ Nat.gcd_dvd_right p q) h
    have d2 := (e.mul_left e).dvd_of_dvd_mul_left d
    exact Nat.dvd_add (Nat.dvd_trans (Nat.dvd_mul_right p p) d2)
      (Nat.dvd_trans (ih (by grind) d2) (Nat.dvd_mul_left _ _))

theorem countPow (l : List Nat) (f : ∀ q ∈ l, IsPrime q) (p : Nat) (pr : IsPrime p) :
 ∃ r, l.prod=p^(l.count p)*r ∧ ¬p∣r := by
 induction l with
 | nil =>
  refine ⟨1,rfl,?_⟩
  intro h; have := Nat.le_of_dvd (by decide : 0<1) h; have := pr.1; omega
 | cons q t ih =>
  obtain ⟨r,h,n⟩ := ih (by grind)
  have pq := f q (by simp)
  by_cases e : q=p
  · subst q; exact ⟨r,by simp [h,Nat.pow_succ',Nat.mul_assoc],n⟩
  · refine ⟨q*r,by simp [e,h]; grind,?_⟩
    intro d
    rcases dvd_of_prime_dvd_mul pr d with g|g
    · have := pq.2 p g; have := pr.1; omega
    · contradiction

theorem modL (l : List Nat) (f : ∀ q ∈ l, IsPrime q) :
 L l%3=(l.count 2+2*l.count 3)%3 := by
 induction l with
 | nil => rfl
 | cons p t ih =>
  specialize ih (by grind)
  have hp := (f p (by simp)).1
  rw [L,List.count_cons,List.count_cons]
  by_cases a : p=2
  · subst p; rw [show prodPrimesLe 1 (2-1)=1 by decide]; simp; omega
  by_cases b : p=3
  · subst p; rw [show prodPrimesLe 1 (3-1)=2 by decide]; simp; omega
  rw [prodPrimesLe_split 1 3 _ (by decide) (by omega),show prodPrimesLe 1 3=6 by decide]
  simp [a,b]; omega


theorem noNine (l : List Nat) (f : ∀ q ∈ l, IsPrime q)
 (allowed : ∀ p, IsPrime p → ¬p^p ∣ l.prod) (nine : 9 ∣ l.prod) :
 derivative l ≠ L l := by
 have two : IsPrime 2 := isPrime_of_no_small_dvd (B:=2) (by decide) (by decide) (by decide)
 have upper (p : Nat) (hp : IsPrime p) : l.count p<p := by
  obtain ⟨r,eq,_⟩ := countPow l f p hp
  apply Nat.lt_of_not_ge; intro e
  exact allowed p hp (eq.symm ▸ Nat.dvd_trans (Nat.pow_dvd_pow p e) (Nat.dvd_mul_right _ r))
 have c2 := upper 2 two
 have c3 := upper 3 isPrime_3
 obtain ⟨r,e,nr⟩ := countPow l f 3 isPrime_3
 have u : l.count 3=2 := by
  have d := nine
  rw [e] at d
  rcases (show l.count 3=0 ∨ l.count 3=1 ∨ l.count 3=2 by omega) with t|t|t
  · rw [t] at d; simp at d; omega
  · rw [t] at d; simp at d; omega
  · exact t
 have := obstruction l 3 isPrime_3 f nine
 have := modL l f
 omega
end ArithDeriv
#print axioms ArithDeriv.obstruction
#print axioms ArithDeriv.noNine
