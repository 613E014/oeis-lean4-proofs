import SRSRowsR6

namespace SRSTriangle
namespace Cheb
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

def Val (p x e : Nat) := ∃ u, x=p^e*u ∧ ¬p∣u

variable {p x y a b : Nat}
theorem vMul (hp : IsPrime p) (u : Val p x a) (v : Val p y b) : Val p (x*y) (a+b) := by
 obtain ⟨r,hr,kr⟩ := u
 obtain ⟨s,hs,ks⟩ := v
 exact ⟨r*s,by rw [hr,hs,Nat.pow_add];ac_rfl,
   fun h => (dvd_of_prime_dvd_mul hp h).elim kr ks⟩

theorem vDvd (u : Val p x a) : p^a ∣ x := by
 obtain ⟨r,h,_⟩ := u
 exact ⟨_,h⟩

theorem vMax (hp : IsPrime p) (u : Val p x a) (v : p^b ∣ x) : b≤a := by
 obtain ⟨r,h,g⟩ := u
 have co : Nat.Coprime p r := by
  unfold Nat.Coprime
  rcases hp.2 _ (Nat.gcd_dvd_left p r) with f|f
  · exact f
  · exact False.elim (g (f ▸ Nat.gcd_dvd_right p r))
 rw [h] at v
 have e : p^b ∣ p^a := (co.pow_left b).dvd_of_dvd_mul_right v
 have l := Nat.le_of_dvd (Nat.pow_pos (by have := hp.1;omega)) e
 exact Nat.le_of_not_gt fun z => Nat.not_le_of_lt (Nat.pow_lt_pow_right hp.1 z) l

theorem byPowers (x y : Nat) (hx : 1≤x)
 (h : ∀ p r, IsPrime p → p^r ∣ x → p^r ∣ y) : x ∣ y := by
 induction x using Nat.strongRecOn with
 | ind x ih =>
  by_cases e : x=1
  · simp [e]
  obtain ⟨q,pr,g⟩ := exists_prime_dvd (by omega : 2≤x)
  obtain ⟨r,u,k,l,hu⟩ := extract_prime_power hx pr
  have d : q^r∣x := ⟨_,k⟩
  have f : u∣x := ⟨_,by rw [k,Nat.mul_comm]⟩
  have lt : u<x := by
   have := Nat.le_of_dvd hx f
   exact Nat.lt_of_le_of_ne this (by intro eq; exact l (eq.symm ▸ g))
  have co : Nat.Coprime q u := by
   unfold Nat.Coprime
   rcases pr.2 _ (Nat.gcd_dvd_left q u) with a|a
   · exact a
   · exact False.elim (l (a ▸ Nat.gcd_dvd_right q u))
  have j := ih u lt hu (fun p t hp ht => h p t hp (Nat.dvd_trans ht f))
  rw [k]; exact (co.pow_left r).mul_dvd_of_dvd_of_dvd (h _ _ pr d) j

def A (n : Nat) := fact (30*n)*fact n
def G (n : Nat) := fact (15*n)*fact (10*n)*fact (6*n)
def R (n : Nat) := A n/G n
def top (n p k : Nat) := legendreSum p (30*n) k + legendreSum p n k
def bot (n p k : Nat) := legendreSum p (15*n) k + legendreSum p (10*n) k + legendreSum p (6*n) k

theorem vals (n : Nat) (hp : IsPrime p) :
 Val p (A n) (top n p (30*n)) ∧ Val p (G n) (bot n p (30*n)) := by
 have aux (k : Nat) (h : k≤30*n) : Val p (fact k) (legendreSum p k (30*n)) := by
  rw [legendreSum_mono_fuel hp.1 (Nat.le_refl k) h]
  exact fact_prime_exp p k hp
 exact ⟨vMul hp (aux _ (by omega)) (aux _ (by omega)),
  vMul hp (vMul hp (aux _ (by omega)) (aux _ (by omega))) (aux _ (by omega))⟩

theorem floors (n d : Nat) :
 let t:=30*n/d+n/d
 let b:=15*n/d+10*n/d+6*n/d
 b≤t ∧ t≤b+1 ∧ (30*n<d → t=b) ∧ (5*n<d → d≤30*n → t=b+1) := by
 have aux (a b : Nat) (pa : 0<a) (e : a*b=30) : b*n/d=30*n/d/a := by
  rw [Nat.div_div_eq_div_mul,Nat.mul_comm d,←e,Nat.mul_assoc,Nat.mul_div_mul_left _ _ pa]
 dsimp only
 by_cases e : 30*n<d
 · simp [Nat.div_eq_of_lt e,Nat.div_eq_of_lt (by omega : n<d),Nat.div_eq_of_lt (by omega : 15*n<d),
     Nat.div_eq_of_lt (by omega : 10*n<d),Nat.div_eq_of_lt (by omega : 6*n<d)]
   omega
 have last : 5*n<d → 1≤30*n/d ∧ 30*n/d<6 := by
  intro h
  exact ⟨(Nat.le_div_iff_mul_le (by omega : 0<d)).mpr (by omega),
   (Nat.div_lt_iff_lt_mul (by omega : 0<d)).mpr (by omega)⟩
 have q := aux 30 1 (by decide) (by decide)
 rw [Nat.one_mul] at q
 rw [aux 2 15 (by decide) (by decide),aux 3 10 (by decide) (by decide),
     aux 5 6 (by decide) (by decide),q]
 have rem := Nat.mod_lt (30*n/d) (by decide : 0<30)
 omega

theorem diff (n : Nat) (hp : IsPrime p) (k : Nat) :
 bot n p k ≤ top n p k ∧ (top n p k-bot n p k ≤ k ∧
 p^(top n p k-bot n p k) ≤ max 1 (30*n)) ∧
 (0<k → 5*n<p → p≤30*n → bot n p k<top n p k) := by
 induction k with
 | zero => simp [bot,top,legendreSum];omega
 | succ k ih =>
  have hf := floors n (p^(k+1))
  dsimp only at hf
  have inc : top n p (k+1)=top n p k + (30*n/p^(k+1)+n/p^(k+1)) := by
   unfold top; rw [legendreSum,legendreSum]; omega
  have inc' : bot n p (k+1)=bot n p k + (15*n/p^(k+1)+10*n/p^(k+1)+6*n/p^(k+1)) := by
   unfold bot; rw [legendreSum,legendreSum,legendreSum]; omega
  refine ⟨by omega,⟨by omega,?_⟩,?_⟩
  · by_cases e : 30*n<p^(k+1)
    · have := hf.2.2.1 e
      rw [show top n p (k+1)-bot n p (k+1)=top n p k-bot n p k by omega]
      exact ih.2.1.2
    exact Nat.le_trans (Nat.pow_le_pow_right (show 0<p by have := hp.1;omega)
      (show top n p (k+1)-bot n p (k+1)≤k+1 by omega)) (by omega)
  · intro _ h1 h2
    cases k with
    | zero => rw [Nat.pow_one] at hf inc inc'; have := hf.2.2.2 h1 h2;omega
    | succ k => have := ih.2.2 (by omega) h1 h2;omega


theorem gpos (n : Nat) : 0<G n := Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _)) (fact_pos _)
theorem identity (n : Nat) : R n * G n = A n := by
 apply Nat.div_mul_cancel
 apply byPowers _ _ (gpos n)
 intro p r hp g
 have v := vals n hp
 have u := Nat.le_trans (vMax hp v.2 g) (diff n hp (30*n)).1
 exact Nat.dvd_trans (Nat.pow_dvd_pow p u) (vDvd v.1)
theorem rpos (n : Nat) : 1≤R n := by
 have t : 0<A n := Nat.mul_pos (fact_pos _) (fact_pos _)
 rw [←identity] at t
 by_cases e : R n=0
 · rw [e,Nat.zero_mul] at t;omega
 omega

theorem upperPP {n r : Nat} (hn : 1≤n) (hp : IsPrime p) (h : p^r∣R n) : p^r≤30*n := by
 have v := vals n hp
 have a : p^(r+bot n p (30*n)) ∣ A n := by
  rw [←identity,Nat.pow_add];exact Nat.mul_dvd_mul h (vDvd v.2)
 have := vMax hp v.1 a
 exact Nat.le_trans (Nat.pow_le_pow_right (show 0<p by have := hp.1;omega)
   (show r≤top n p (30*n)-bot n p (30*n) by omega))
   (Nat.le_trans (diff n hp (30*n)).2.1.2 (by omega))

theorem lowerP {n : Nat} (hp : IsPrime p) (l : 5*n<p) (u : p≤30*n) : p ∣ R n := by
 have v := vals n hp
 by_cases e : p∣R n
 · exact e
 have vr : Val p (R n) 0 := ⟨R n,by simp,e⟩
 have vl := vMul hp vr v.2
 rw [identity,Nat.zero_add] at vl
 have := vMax hp vl (vDvd v.1)
 have := (diff n hp (30*n)).2.2 (by omega) l u
 omega

theorem grow (m k : Nat) :
 fact m*m^k ≤ fact (m+k) ∧ fact (m+k) ≤ fact m*(m+k)^k := by
 induction k with
 | zero => simp
 | succ k ih =>
  rw [←Nat.add_assoc,fact,Nat.pow_succ,Nat.pow_succ (m+k+1),←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm (m+k+1)]
  exact ⟨Nat.mul_le_mul ih.1 (by omega),Nat.mul_le_mul_right _
   (Nat.le_trans ih.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))⟩

def Growth (f : Nat → Nat) (c e n : Nat) :=
 (f n*c)*n^e ≤ f (n+1) ∧ f (n+1) ≤ (f n*c)*(n+1)^e

theorem gFact (k n : Nat) : Growth (fun t => fact (k*t)) (k^k) k n := by
 unfold Growth;dsimp only
 have h := grow (k*n) k
 rw [Nat.mul_add,Nat.mul_one]
 rw [Nat.mul_pow,show (k*n+k)^k=k^k*(n+1)^k by rw [←Nat.mul_pow,Nat.mul_add,Nat.mul_one],
     ←Nat.mul_assoc,←Nat.mul_assoc] at h
 exact h

theorem gMul {f g : Nat → Nat} {c d e l n : Nat} (h : Growth f c e n) (k : Growth g d l n) :
 Growth (fun t => f t*g t) (c*d) (e+l) n := by
 unfold Growth; dsimp only
 constructor
 · rw [Nat.pow_add];exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul h.1 k.1)
 · rw [Nat.pow_add];exact Nat.le_trans (Nat.mul_le_mul h.2 k.2) (Nat.le_of_eq (by ac_rfl))

def ca := (30:Nat)^30*1^1
def cg := (15:Nat)^15*10^10*6^6
theorem ga (n : Nat) : Growth A ca 31 n := by
 have h := gMul (gFact 30 n) (gFact 1 n)
 unfold A ca
 simpa only [Nat.one_mul] using h
theorem gg (n : Nat) : Growth G cg 31 n := gMul (gMul (gFact 15 n) (gFact 10 n)) (gFact 6 n)

theorem twist (x y z : Nat) : x*(y*z)=x*z*y := by ac_rfl
theorem shuffle (a b c d e : Nat) : (a*b)*(c*d)*e=c*(a*e)*(b*d) := by ac_rfl
theorem rot (a b c d : Nat) : a*(b*c*d)=b*a*d*c := by ac_rfl
theorem rstep (n : Nat) :
 2^39*(R n*n^31) ≤ R (n+1)*(n+1)^31 ∧
 R (n+1)*n^31 ≤ 2^40*(R n*(n+1)^31) := by
 have pos := Nat.mul_pos (gpos n) (show 0<cg by decide)
 constructor
 · apply Nat.le_of_mul_le_mul_right _ pos
   calc
    _ = (R n*G n)*(2^39*cg)*n^31 := by ac_rfl
    _ ≤ A n*ca*n^31 := by rw [identity]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))
    _ ≤ A (n+1) := (ga n).1
    _ ≤ R (n+1)*(G n*cg*(n+1)^31) := by rw [←identity];exact Nat.mul_le_mul_left _ (gg n).2
    _ = _ := twist _ _ _
 · apply Nat.le_of_mul_le_mul_right _ pos
   calc
    _ = R (n+1)*(G n*cg*n^31) := (twist _ _ _).symm
    _ ≤ R (n+1)*G (n+1) := Nat.mul_le_mul_left _ (gg n).1
    _ ≤ A n*ca*(n+1)^31 := by rw [identity];exact (ga n).2
    _ ≤ (R n*G n)*(2^40*cg)*(n+1)^31 := by rw [identity];exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))
    _ = _ := shuffle _ _ _ _ _

theorem size (n : Nat) (hn : 1≤n) :
 2^(39*n) ≤ 2^39*(R n*n^31) ∧ R n≤2^(40*n)*n^31 := by
 induction n with
 | zero => omega
 | succ n ih =>
  by_cases e : n=0
  · subst n
    constructor
    · simp
      exact Nat.le_mul_of_pos_right _ (rpos _)
    · decide +kernel
  obtain ⟨l,u⟩ := ih (by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.pow_add,Nat.mul_add 40,Nat.mul_one,Nat.pow_add 2 _ 40]
  constructor
  · rw [Nat.mul_comm _ (2^39)]
    exact Nat.mul_le_mul_left _ (Nat.le_trans l (rstep n).1)
  · apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=31) (show 0<n by omega))
    exact Nat.le_trans (rstep n).2 (Nat.le_trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right ((n+1)^31) u)) (Nat.le_of_eq (rot _ _ _ _)))


theorem ranges (l : Nat) (hl : 4096≤l) :
 ∃ t s : Nat, s=2^t ∧ 4096*(s*s)≤l ∧ l<16384*(s*s) := by
 induction l using Nat.strongRecOn with
 | ind l ih =>
  by_cases e : l<16384
  · exact ⟨0,1,rfl,by omega,by omega⟩
  obtain ⟨t,s,g,a,b⟩ := ih (l/4) (by omega) (by omega)
  refine ⟨t+1,s*2,by rw [g,Nat.pow_succ],?_⟩
  rw [show s*2*(s*2)=4*(s*s) by grind];omega
theorem loss (l : Nat) (hl : 4096≤l) :
 ∃ B : Nat, B ≤ 180*(l+1) ∧ 240*l < (B+1)*(B+1) ∧ (240*l)^(B+93)≤2^(12*l) := by
 obtain ⟨t,s,g,a,b⟩ := ranges l hl
 have gt : t+1≤s := by
  rw [g]; clear g a b;induction t with
  | zero => decide
  | succ t ih => rw [Nat.pow_succ];omega
 have sq := Nat.le_mul_of_pos_left s (show 0<s by omega)
 refine ⟨2048*s,by omega,?_,?_⟩
 · rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,
    show 2048*s*(2048*s)=4194304*(s*s) by grind];omega
 have up : 240*l ≤ 2^(22+2*t) := by
  rw [Nat.pow_add,Nat.mul_comm 2 t,Nat.pow_mul,←g,Nat.pow_two];omega
 have prod := Nat.mul_le_mul (show 22+2*t≤22*s by omega) (show 2048*s+93≤2141*s by omega)
 rw [show 22*s*(2141*s)=47102*(s*s) by grind] at prod
 apply Nat.le_trans (Nat.pow_le_pow_left up _)
 rw [←Nat.pow_mul]
 exact Nat.pow_le_pow_right (by decide) (by omega)

theorem prim (m : Nat) (hm : 1≤m) :
 prodPrimesLe 1 (180*m) ≤ R (6*m)*(R m*4^(5*m)) := by
 have h (n : Nat) : prodPrimesLe (5*n+1) (30*n) ≤ R n :=
  Nat.le_of_dvd (rpos n) (prodPrimesLe_dvd_of_all_dvd _ _ _ (rpos n)
   (fun p hp l u => lowerP hp (by omega) u))
 have g := h (6*m)
 rw [show 5*(6*m)=30*m by omega,show 30*(6*m)=180*m by omega] at g
 rw [prodPrimesLe_split 1 (30*m) _ (by omega) (by omega),
    prodPrimesLe_split 1 (5*m) _ (by omega) (by omega)]
 exact Nat.mul_le_mul g (Nat.mul_le_mul (h m) (primorial_le_four_pow _))

theorem rearr (a b c d t x : Nat) :
 a*(t*((b*x)*((c*x)*d))*x) = a*(b*(c*d))*(t*(x*x*x)) := by ac_rfl
theorem broad (l : Nat) (hl : 4096≤l) :
 ∃ q, IsPrime q ∧ 180*(l+1)<q ∧ q≤240*l := by
 apply Classical.byContradiction
 intro no
 obtain ⟨B,b,sq,z⟩ := loss l hl
 have pp (p r : Nat) (hp : IsPrime p) (h : p^r∣R (8*l)) : p^r≤240*l :=
  Nat.le_trans (upperPP (by omega) hp h) (by omega)
 have ub (p : Nat) (hp : IsPrime p) (h : p∣R (8*l)) : p≤180*(l+1) := by
  have t := pp p 1 hp (by simpa using h)
  rw [Nat.pow_one] at t
  exact Nat.le_of_not_gt (fun u => no ⟨p,hp,u,t⟩)
 have rr := smooth_factor_upper (by omega : 1≤240*l) sq _ _ (rpos (8*l)) ub pp
 have uv := prim (l+1) (by omega)
 have lo : prodPrimesLe (B+1) (180*(l+1)) ≤ prodPrimesLe 1 (180*(l+1)) := by
  rw [prodPrimesLe_split 1 B _ (by omega) b]
  exact Nat.le_mul_of_pos_right _ (prodPrimesLe_pos ..)
 rw [Nat.min_eq_right b] at rr
 have r := Nat.le_trans rr (Nat.mul_le_mul_left _ (Nat.le_trans lo uv))
 have up (n : Nat) (hn : 1≤n) (h : n≤240*l) : R n ≤ 2^(40*n)*(240*l)^31 :=
   Nat.le_trans (size n hn).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
 have u := Nat.le_trans r (Nat.mul_le_mul_left _ (Nat.mul_le_mul
   (up (6*(l+1)) (by omega) (by omega)) (Nat.mul_le_mul_right _ (up (l+1) (by omega) (by omega)))))
 have f := Nat.le_trans (size (8*l) (by omega)).1 (Nat.mul_le_mul_left  (2^39)
   (Nat.mul_le_mul u (Nat.pow_le_pow_left (by omega : 8*l≤240*l) 31)))
 have e : 2^(39*(8*l)) ≤
    2^(39+(40*(6*(l+1))+(40*(l+1)+2*(5*(l+1)))))*(240*l)^(B+93) := by
  apply Nat.le_trans f
  rw [Nat.pow_add 2 39,Nat.pow_add 2 (40*(6*(l+1))),Nat.pow_add 2 (40*(l+1)),
     Nat.pow_mul 2 2,show (2:Nat)^2=4 by decide,Nat.pow_add (240*l) B,
     show (240*l)^93=(240*l)^31*(240*l)^31*(240*l)^31 by rw [←Nat.pow_add,←Nat.pow_add]]
  exact Nat.le_of_eq (rearr _ _ _ _ _ _)
 have k := Nat.le_trans e (Nat.mul_le_mul_left _ z)
 rw [←Nat.pow_add] at k
 exact Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 2≤2) (by omega)) k

theorem interval (x : Nat) (hx : 1000000≤x) :
 ∃ q, IsPrime q ∧ 3*x<4*q ∧ q<x := by
 obtain ⟨q,hq,l,u⟩ := broad ((x-1)/240) (by omega)
 exact ⟨q,hq,by omega,by omega⟩
end Cheb

theorem windowsAll (i : Nat) : Windows i := by
 intro a lo _ b
 by_cases h : a≤11
 · exact smallWindows 13 (by decide) a lo h b
 have t : 531441≤3^a := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 12≤a)
 rw [Nat.pow_succ]
 cases b with
 | false =>
  obtain ⟨q,hq,l,u⟩ := Cheb.interval (2*3^a) (by omega)
  exact ⟨q,hq,by omega,by omega,by simp;omega⟩
 | true =>
  obtain ⟨q,hq,l,u⟩ := Cheb.interval (3^a*3) (by omega)
  exact ⟨q,hq,by omega,u,by simp;omega⟩

theorem doublePrime_unconditional (p j k : Nat) (hp : IsPrime p) (op : p%2=1)
 (h : IsMinT (2*p) j k) (hj : 3≤j) : k%2=1 :=
 doublePrime p j k hp op h hj (windowsAll p)

theorem row4_odd {j k : Nat} (h : IsMinT 4 j k) (hj : 3≤j) : k%2=1 := by
 by_cases e : j=3
 · subst j; exact third (by decide) h
 by_cases g : k%2=0
 · have := obstruction h g;omega
 omega
end SRSTriangle
#print axioms SRSTriangle.Cheb.interval
#print axioms SRSTriangle.windowsAll
#print axioms SRSTriangle.doublePrime_unconditional
#print axioms SRSTriangle.row4_odd







