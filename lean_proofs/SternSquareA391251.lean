import Std
namespace Stern
set_option maxHeartbeats 1200000

open Lean.Grind

variable {R : Type} [CommSemiring R]
def pair (x : R) (n : Nat) : R × R :=
 if n=0 then (0,1)
 else
  let z := pair x (n/2)
  if n%2=0 then (x*z.1,z.1+z.2) else (z.1+z.2,x*z.2)
termination_by n
decreasing_by omega
def B (x : R) (n : Nat) := (pair x n).1
theorem zero (x : R) : B x 0=0 := by rw [B,pair]; rfl
theorem one (x : R) : B x 1=1 := by
 rw [B,pair]; simp; rw [pair]; simp; grind
theorem left (x : R) (n : Nat) : pair x (2*n)=(x*(pair x n).1,(pair x n).1+(pair x n).2) := by
 by_cases h : n=0
 · subst n; simp; rw [pair]; simp; grind
 rw [pair]; simp; grind
theorem right (x : R) (n : Nat) : pair x (2*n+1)=((pair x n).1+(pair x n).2,x*(pair x n).2) := by
 rw [pair]; simp [show (2*n+1)/2=n by omega,show (2*n+1)%2=1 by omega]
theorem consecutive (x : R) (n : Nat) : (pair x n).2=B x (n+1) := by
 induction n using Nat.strongRecOn with
 | ind n ih =>
  by_cases e : n=0
  · subst n; rw [one,pair]; rfl
  let k := n/2
  have t := ih k (by unfold k; omega)
  unfold B at t ⊢
  rcases (show n=2*k ∨ n=2*k+1 by unfold k; omega) with a|a
  · rw [a,left,right]
  · rw [a,right,show 2*k+1+1=2*(k+1) by omega,left]; simp [t]
theorem even (x : R) (n : Nat) : B x (2*n)=x*B x n := by unfold B; rw [left]
theorem odd (x : R) (n : Nat) : B x (2*n+1)=B x n+B x (n+1) := by
 rw [B,right]; simp [consecutive,B]
def geom (x : R) : Nat → R
| 0 => 0
| n+1 => x^n+geom x n
theorem geomStep (x : R) (n : Nat) : geom x (n+1)=x*geom x n+1 := by
 induction n with
 | zero => simp [geom]; grind
 | succ n ih =>
   rw [geom,Semiring.pow_succ]
   conv => rhs; rw [geom]
   rw [ih]; grind
theorem powers (x : R) (n u : Nat) : B x (2^n*u)=x^n*B x u := by
 induction n with
 | zero => simp; grind
 | succ n ih =>
  rw [Nat.pow_succ',Nat.mul_assoc,even,ih,Semiring.pow_succ]; grind
theorem mersenne (x : R) (n : Nat) : B x (2^n-1)=geom x n := by
 induction n with
 | zero => exact zero x
 | succ n ih =>
  have pos := Nat.pow_pos (a:=2) (n:=n) (by decide)
  rw [Nat.pow_succ,show 2^n*2-1=2*(2^n-1)+1 by omega,odd,ih,Nat.sub_add_cancel pos]
  have p := powers x n 1
  rw [Nat.mul_one,one] at p
  rw [p,geom]; grind
theorem addOne (x : R) (n u : Nat) :
 B x (2^n*u+1)=geom x n*B x u+B x (u+1) := by
 induction n with
 | zero => simp [geom]; grind
 | succ n ih => rw [Nat.pow_succ',Nat.mul_assoc,odd,ih,powers,geom]; grind
theorem square (x : R) (n : Nat) :
 B x ((2^n-1)^2)=B x (2^n-1)^2 := by
 cases n with
 | zero => simp [zero]; grind
 | succ n =>
  have eq : (2^(n+1)-1)^2=2^(n+1)*(2*(2^n-1))+1 := by
   have pos := Nat.pow_pos (a:=2) (n:=n) (by decide)
   rw [Nat.pow_succ 2 n]
   obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le pos
   rw [ht,show (1+t)*2-1=2*t+1 by omega,show 1+t-1=t by omega]; grind
  rw [eq,addOne,even,mersenne,show 2*(2^n-1)+1=2^(n+1)-1 by
   rw [Nat.pow_succ 2 n]; have := Nat.pow_pos (a:=2) (n:=n) (by decide); omega,mersenne,geomStep]
  grind



def Pal (k : Nat) := ∃ w : Nat, k<2^w ∧ 2^w≤2*k ∧
 ∀ i<w, k/2^i%2=k/2^(w-1-i)%2

theorem bit (x p a : Nat) (l : p*a≤x) (u : x<p*(a+1)) : x/p=a := by
 have pos : 0<p := by cases p <;> simp_all <;> omega
 have t := (Nat.le_div_iff_mul_le pos).mpr (show a*p≤x by rw [Nat.mul_comm]; exact l)
 have s := (Nat.div_lt_iff_lt_mul pos).mpr (show x<(a+1)*p by rw [Nat.mul_comm]; exact u)
 omega

theorem largeCube (n : Nat) : ¬ Pal ((2^(n+3)-1)^3) := by
 rintro ⟨w,lo,hi,h⟩
 let a := 2^n
 let b := 2^(n+3)
 let x := (b-1)^3
 have pa : 1≤a := Nat.pow_pos (by decide)
 have be : b=8*a := by unfold b a; rw [Nat.pow_add]; omega
 have cube : x+3*b*b+1=b*b*b+3*b := by
  unfold x
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 1≤b by omega)
  rw [ht,show 1+t-1=t by omega]; grind
 have aa : 1≤a*a := Nat.mul_pos pa pa
 have ab : a*a≤a*a*a := by simpa using Nat.mul_le_mul_left (a*a) pa
 have a2 : a≤a*a := by simpa using Nat.mul_le_mul_left a pa
 have ep : 2^(3*(n+3))=b*b*b := by
  unfold b; rw [Nat.mul_comm,Nat.pow_mul]; grind
 change x<2^w at lo
 change 2^w≤2*x at hi
 have hp : x<b*b*b ∧ b*b*b≤2*x := by rw [be] at cube ⊢; grind
 have ew : w=3*(n+3) := by
  rcases Nat.lt_trichotomy w (3*(n+3)) with t|t|t
  · have q := Nat.pow_le_pow_right (n:=2) (i:=w+1) (j:=3*(n+3)) (by decide) t
    rw [ep,Nat.pow_succ] at q; omega
  · exact t
  · have q := Nat.pow_le_pow_right (n:=2) (i:=3*(n+3)+1) (j:=w) (by decide) t
    rw [Nat.pow_succ,ep] at q; omega
 have e := h (n+1) (by omega)
 clear h
 change x/2^(n+1)%2=x/2^(w-1-(n+1))%2 at e
 have top : 2^(w-1-(n+1))=2*b*b := by
  rw [show w-1-(n+1)=(n+3)+(n+3)+1 by omega,Nat.pow_succ,Nat.pow_add]
  unfold b; grind
 have low : x/(a*2)=4*(b*b-3*b+3)-1 := by
  have c : 3*b≤b*b := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left b (show 3≤b by omega)
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le c
  have e' : x+1=b*(z+3) := by grind
  rw [show b*b-3*b=z by omega,show 4*(z+3)-1=4*z+11 by omega]
  rw [be] at e'
  apply bit <;> grind
 have high : x/(2*b*b)=4*a-2 := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le pa
  rw [ht,show 4*(1+t)-2=2+4*t by omega]
  rw [be,ht] at cube ⊢
  apply bit <;> grind
 rw [top,Nat.pow_succ,low,high] at e; omega

theorem cubePalindrome (n : Nat) (pos : 1≤n) :
 Pal ((2^n-1)^3) ↔ n=1 ∨ n=2 := by
 rcases (show n=1 ∨ n=2 ∨ ∃ k,n=k+3 by
    by_cases c : n≤2
    · omega
    · exact .inr (.inr ⟨n-3,by omega⟩)) with rfl|rfl|⟨k,rfl⟩
 · exact iff_of_true ⟨1,by decide,by decide,by intro i hi; have e : i=0 := (by omega); rw [e]⟩ (by decide)
 · refine iff_of_true ⟨5,by decide,by decide,?_⟩ (by decide)
   intro i hi; rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with e|e|e|e|e <;> subst i <;> decide
 · exact iff_of_false (largeCube k) (by omega)
end Stern
#print axioms Stern.even
#print axioms Stern.odd
#print axioms Stern.mersenne
#print axioms Stern.square
#print axioms Stern.cubePalindrome



