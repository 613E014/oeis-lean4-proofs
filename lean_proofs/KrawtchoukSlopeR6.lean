import KrawtchoukNonzeroA397445
namespace Krawtchouk
namespace More
set_option maxHeartbeats 3000000

def Slope (f g : Nat → Int) (n : Nat) :=
 Varies g (n-1) 0 ∧ ∀ j, j+1<n → f (j+1)-f j=2*g j

variable {f g : Nat → Int} {n : Nat}
theorem tel (v : Slope f g n) (j u : Nat) (h : j+u<n) :
 f (j+u)-f j=2*S (fun x=>g (j+x)) u := by
 induction u with
 | zero => simp [S]
 | succ u ih =>
  have := v.2 (j+u) (by omega)
  rw [stepS,←Nat.add_assoc];specialize ih (by omega);omega

theorem slide (v : Slope f g n) {j u} (h : j+u<n) :
 Varies (fun x=>g (j+x)) u 0 := by
 intro a t l;dsimp;rw [←Nat.add_assoc]; exact v.1 a (j+t) (by omega)

theorem varied (v : Slope f g n) : Varies f n 0 := by
 intro a j l
 obtain ⟨t,e⟩ := sumDiv _ _ (slide v l) a (by omega)
 rw [tel v _ _ l,e,Nat.add_zero,Int.pow_succ]
 exact ⟨t,by ac_rfl⟩

theorem evenV (v : Varies f n 0) {a} (l : 2*2^a≤n+1) :
 Varies (fun i=>f (2*i)) (2^a) 1 := by
 intro t j hj; dsimp
 rw [Nat.mul_add,Nat.mul_comm 2 (2^t),←Nat.pow_succ]
 exact v (t+1) (2*j) (by rw [Nat.pow_succ];omega)

theorem pairSum (v : Slope f g n) (u : Nat) (l : 2*u≤n) :
 S f (2*u)=2*(S (fun j=>f (2*j)) u + S (fun j=>g (2*j)) u) := by
 induction u with
 | zero => simp [S]
 | succ u ih =>
  have := v.2 (2*u) (by omega)
  rw [show 2*(u+1)=2*u+1+1 by omega,stepS,stepS,ih (by omega),stepS _ u, stepS _ u];omega

theorem momentSlope (v : Slope f g n) (h : Nat) (pos : 1≤h) (l : 2^h≤n) :
 ∃ z : Int, S f (2^h)=2^h*(f 0+g 0+2*z) := by
 cases h with
 | zero => omega
 | succ a =>
  rw [Nat.pow_succ'] at l ⊢
  obtain ⟨x,hx⟩ := sumBound _ _ _ (evenV (varied v) (a:=a) (by omega)) a (by omega)
  obtain ⟨y,hy⟩ := sumBound _ _ _ (evenV v.1 (a:=a) (by omega)) a (by omega)
  rw [Int.pow_succ] at hx hy ⊢
  simp only [Nat.mul_zero] at hx hy
  rw [pairSum v _ l,Int.sub_eq_iff_eq_add.mp hx,Int.sub_eq_iff_eq_add.mp hy]
  exact ⟨x+y,by grind⟩

theorem parity (v : Varies f n 0) (j : Nat) (l : j<n) : f j%2=f 0%2 := by
 induction j with
 | zero => rfl
 | succ j ih =>
  have t : (2:Int) ∣ f (j+1)-f j := v 0 j (by simpa using l)
  specialize ih (by omega);omega

theorem slopeShift (v : Slope f g n) (j u : Nat) (l : j+u≤n) :
 Slope (fun i => f (j+i)) (fun i => g (j+i)) u := by
 constructor
 · intro a t ha;have := Nat.pow_pos (a:=2) (n:=a) (by decide);dsimp;rw [←Nat.add_assoc];exact v.1 a (j+t) (by omega)
 · intro t ht;dsimp;rw [←Nat.add_assoc];exact v.2 _ (by omega)



theorem sumEven (v : Slope f g n) (e : f 0%2=0) (d : g 0%2=0)
 (a j : Nat) (l : j+2^a≤n) : (2:Int)^(a+1) ∣ S (fun i=>f (j+i)) (2^a) := by
 have pv := Nat.pow_pos (a:=2) (n:=a) (by decide)
 have ev := parity (varied v) j (by omega)
 by_cases z : a=0
 · subst a; simp [S,List.range_succ];omega
 have p : 2≤2^a := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) (by omega)
 have od := parity v.1 j (by omega)
 obtain ⟨x,hx⟩ := momentSlope (slopeShift v j _ l) a (by omega) (by omega)
 rw [Nat.add_zero] at hx
 rw [hx,Int.pow_succ]
 have : (2:Int) ∣ (f j+g j+2*x) := by omega
 exact Int.mul_dvd_mul_left _ this

theorem kslope (N i : Nat) : Slope (K (N+1) (i+1)) (fun j=> -K N i j) (N+2) := by
 constructor
 · intro a j l
   obtain ⟨t,ht⟩ := kVar N i a j (by omega)
   exact ⟨-t,by dsimp;rw [Int.mul_neg,←ht];omega⟩
 · intro j l;dsimp;rw [kStep _ _ _ (by omega)];omega

theorem zeroK (N i : Nat) : K N i 0=binom N i := by simp [K,factors,coeff_replicate_one]

theorem highK (N i : Nat)
 (e : binom (N+1) (i+1)%2=0) (d : binom N i%2=0) :
 Varies (K (N+2) (i+2)) (N+3) 1 := by
 intro a j l
 have vv := kslope N i
 obtain ⟨x,hx⟩ := sumEven vv (by rw [zeroK];omega) (by rw [zeroK];omega) a j (by omega)
 have t := tel (kslope (N+1) (i+1)) j (2^a) (by omega : j+2^a<N+3)
 have u (m : Nat) : S (fun w=> -K (N+1) (i+1) (j+w)) m= -S (fun w=>K (N+1) (i+1) (j+w)) m := by
  induction m with
  | zero => simp [S]
  | succ m ih => rw [stepS,stepS,ih];omega
 rw [t,u,hx,Int.pow_succ]
 exact ⟨-x,by grind⟩

theorem half (v : Slope f g n) (e : f 0%2=0) (eg : g 0%2=0)
 (w : Varies g (n-1) 1) : Slope (fun j=>f j/2) (fun j=>g j/2) n := by
 constructor
 · intro a j l
   obtain ⟨x,hx⟩ := w a j l
   rw [Int.pow_succ,Int.mul_right_comm] at hx
   exact ⟨x,by dsimp; rw [Nat.add_zero]; omega⟩
 · intro j l
   have := v.2 j l
   have a := parity (varied v) j (by omega)
   have b := parity (varied v) (j+1) l
   dsimp
   have := parity v.1 j (by omega);omega


theorem pair4 (n i : Nat) : binom (2*n) (2*i)%4=binom n i%4 := by
 induction n generalizing i with
 | zero =>
  cases i with
  | zero => rfl
  | succ i => rw [show 2*(i+1)=2*i+1+1 by omega];simp [binom]
 | succ n ih =>
  cases i with
  | zero => simp [binom]
  | succ i =>
   have a := ih (i+1)
   have b := ih i
   have c := (binPair n i).2.1
   rw [show 2*(n+1)=2*n+1+1 by omega,show 2*(i+1)=2*i+1+1 by omega] at *
   rw [binom]
   conv => lhs; arg 1; lhs;rw [binom]
   conv => lhs; arg 1; rhs;rw [binom]
   conv => rhs;rw [binom]
   omega

theorem bOne (i : Nat) : binom i 1=i := by
 induction i with
 | zero => rfl
 | succ i ih => rw [binom,ih];simp [binom]

theorem bn (N i : Nat) (hi : i≤N) : N*binom (N-1) (i-1)=binom N i*i ∨ i=0 := by
 by_cases g : i=0
 · exact .inr g
 have t := tripleBin N i 1 1 hi (by omega) (by omega) (by decide)
 simp only [bOne,Nat.sub_self,show ∀ n, binom n 0=1 from fun n=>by rw [binom],Nat.mul_one] at t
 exact .inl t

theorem cross4 {x y u v : Nat} (h : x*u=y*v) (a : x%2=1) (b : v%2=1) (c : u%4=2) : y%4=2 := by
 have t := congrArg (·%4) h
 rw [Nat.mul_mod,Nat.mul_mod y,c] at t
 have g : v%4=1 ∨ v%4=3 := by omega
 rcases g with g|g <;> rw [g] at t <;> omega

theorem pairUp (n i : Nat) (l : i≤n) (e : binom n i%4=2) :
 binom (2*n+1) (2*i)%4=2 ∧ binom (2*n+1) (2*i+1)%4=2 := by
 have f := (pair4 n i).trans e
 constructor
 · have t := tripleBin (2*n+1) (2*i) 1 0 (by omega) (by omega) (by omega) (by omega)
   simp only [bOne,Nat.add_sub_cancel,show ∀ n, binom n 0=1 from fun n=>by rw [binom],Nat.mul_one,Nat.sub_zero] at t
   exact cross4 t (by omega) (by omega) f
 · have t := (bn (2*n+1) (2*i+1) (by omega)).resolve_right (by omega)
   rw [Nat.add_sub_cancel,Nat.add_sub_cancel] at t
   exact cross4 t (by omega) (by omega) f

theorem tripleRow (h i : Nat) (hi : i<3*2^h) :
 (if 2^h≤i ∧ i<2*2^h then binom (3*2^h-1) i%4=2 else binom (3*2^h-1) i%2=1) := by
 induction h generalizing i with
 | zero =>
  have z : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases z with rfl|rfl|rfl <;> decide
 | succ h ih =>
  rw [Nat.pow_succ] at hi ⊢
  have p := Nat.pow_pos (a:=2) (n:=h) (by decide)
  have e := ih (i/2) (by omega)
  rw [show 3*(2^h*2)-1=2*(3*2^h-1)+1 by omega]
  have t := binPair (3*2^h-1) (i/2)
  have a : i=2*(i/2) ∨ i=2*(i/2)+1 := by omega
  split at e
  · have f := pairUp _ _ (by omega) e
    split
    · rcases a with g|g <;> rw [g] <;> omega
    · omega
  · split
    · omega
    · rcases a with g|g <;> rw [g] <;> omega


