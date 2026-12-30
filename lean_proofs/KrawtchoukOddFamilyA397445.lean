import KrawtchoukOddA397445

/-!
# The full family of Krawtchouk permanents of order 2^k + 1

The final statements are odd_family, odd_family_even, odd_family_odd and
odd_family_nonzero. Exact z m means that z is 2^m times an odd integer.

We clear one common odd denominator, group the high even labels by their
elementary symmetric sums, and count the remaining matches by permanent
expansion. Labeled odd-odd slots let us keep all factorials integral.
Dyadic moments separate the leading terms. For odd k the two surviving
squares give one final factor of two.
-/

namespace Krawtchouk.Odd.Family
open Krawtchouk.More
set_option maxHeartbeats 3000000
abbrev Vec := Nat → Int
abbrev Color := Vec × Vec

def dot (cs : List Color) (u v : Nat) : Int :=
  (cs.map (fun c => c.1 u * c.2 v)).sum

def good (k : Nat) (f : Vec) := Varies f (2^(k-1)) 0
def flat (k : Nat) (f : Vec) := Varies f (2^(k-1)) 1
def oz (u : Nat) : Int := 2*(u:Int)+1

inductive Tag where
| base (n : Nat)
| delta (n : Nat)
deriving DecidableEq, Repr

def Tag.w : Tag → Int
| .base n => n
| .delta n => n

/-- Integral data for the four parity blocks. The high labels have a
base value and a divided difference in each even argument. -/
structure Kernel (k a : Nat) where
  D : Int
  odd : D%2=1
  cs : List Color
  valid : ∀ c ∈ cs, good k c.1 ∧ good k c.2 ∧ c.1 0 % 2 = 0 ∧ c.2 0 % 2 = 0
  F : Tag → Vec
  W : Tag → Tag → Int
  Fgood : ∀ t, good k (F t)
  Fflat : ∀ n, flat k (F (.base n))
  Fodd : ∀ n, F (.base n) 0 % 2 = 1
  Wpar : ∀ x y, 2 ∣ W x y - x.w*y.w
  Wsym : ∀ x y, W x y = W y x
  Fdiff : ∀ n u, F (.base (2^(a-1)*n)) u =
    F (.base 0) u + 2^(a-1)*F (.delta n) u
  Wdiff : ∀ n x, W (.base (2^(a-1)*n)) x =
    W (.base 0) x + 2^(a-1)*W (.delta n) x

variable {k a : Nat}

def Kernel.c (B : Kernel k a) : Int := B.D*2^(k-1)

def Kernel.raw (B : Kernel k a) (i j : Nat) : Int :=
  B.c + if i%2 = 1 then
    if j%2 = 1 then -B.D*oz (i/2)*oz (j/2) + dot B.cs (i/2) (j/2)
    else (j:Int) * B.F (.base (j/2)) (i/2)
  else if j%2 = 1 then (i:Int) * B.F (.base (i/2)) (j/2)
  else (i:Int)*(j:Int)*2*B.W (.base (i/2)) (.base (j/2))

def Kernel.Rep (B : Kernel k a) : Prop :=
  ∀ i j, i ≤ 2^k → j ≤ 2^k →
    B.c * K (2^k) i j = (binom (2^k) i : Int) * B.raw i j

/-! ## An integral separated expansion for Krawtchouk entries -/
namespace Build

private theorem sumHead (f : Vec) (n : Nat) :
    S f (n+1) = f 0 + S (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [S,List.range_succ]
  | succ n ih => rw [stepS,ih,stepS _ n,Int.add_assoc]

private def expansion (N i j r : Nat) : Int :=
  (-2:Int)^r * binom j r * binom (N-r) (i-r)

private theorem expandK (N i j : Nat) (hi : i ≤ N) (hj : j ≤ N) :
    K N i j = S (expansion N i j) (i+1) := by
  induction i generalizing N j with
  | zero =>
    have p (l : List Int) : coeff l 1 = 1 := by
      induction l with
      | nil => rfl
      | cons a l ih => rw [coeff,c0]; simp [ih]
    simp [K,p,expansion,S,List.range_succ,binom]
  | succ i ih =>
    cases N with
    | zero => omega
    | succ N =>
      induction j with
      | zero =>
        rw [zeroK,sumHead]
        have z (m : Nat) : S (fun r => expansion (N+1) (i+1) 0 (r+1)) m = 0 := by
          induction m with
          | zero => rfl
          | succ m h => rw [stepS,h]; simp [expansion,binom]
        rw [z]
        simp [expansion,binom]
      | succ j h =>
        have step := kStep N i j (by omega)
        rw [ih N j (by omega) (by omega), h (by omega),sumHead (expansion _ _ j)] at step
        have shift (m : Nat) :
            S (fun r => expansion (N+1) (i+1) (j+1) (r+1)) m =
              S (fun r => expansion (N+1) (i+1) j (r+1)) m + (-2) * S (expansion N i j) m := by
          induction m with
          | zero => rfl
          | succ m hm =>
            rw [stepS,hm,stepS _ m,stepS _ m]
            simp only [expansion,Int.pow_succ,show binom (j+1) (m+1)=binom j (m+1)+binom j m by rw [binom],Int.natCast_add,Nat.succ_sub_succ_eq_sub]
            grind only
        rw [sumHead,shift]
        have e : expansion (N+1) (i+1) (j+1) 0 = expansion (N+1) (i+1) j 0 := by simp [expansion,binom]
        omega

private theorem expandPos (N i j : Nat) (hi : i+1 ≤ N+1) (hj : j ≤ N+1) :
    K (N+1) (i+1) j = binom (N+1) (i+1) +
      S (fun r => (-2:Int)^(r+1) * binom j (r+1) * binom (N-r) (i-r)) (i+1) := by
  rw [expandK _ _ _ hi hj,sumHead]
  simp only [expansion,Nat.sub_zero,show binom j 0=1 by rw [binom],Int.pow_zero,Int.natCast_one,
    Int.one_mul,Nat.succ_sub_succ_eq_sub]

private theorem natBin (n i : Nat) :
    (n+1) * binom n i = binom (n+1) (i+1) * (i+1) := by
  by_cases h : i+1 ≤ n+1
  · exact (bn (n+1) (i+1) h).resolve_right (by omega)
  · rw [bz n i (by omega), bz (n+1) (i+1) (by omega)]; simp

private theorem useBin (n i r : Nat) (hi : i ≤ n) (hr : r ≤ i) :
    binom n r * binom (n-r) (i-r) = binom n i * binom i r := by
  have e := tripleBin n i r r hi (by omega) hr (by omega)
  rw [Nat.sub_self,show binom r r = 1 by rw [asChoose,SRSTriangle.choose_self],
    show binom (n-i) 0 = 1 by rw [binom], Nat.mul_one, Nat.mul_one] at e
  exact e

private def B (r i : Nat) : Int :=
  if i = 0 then (-1)^r else binom (i-1) r

private theorem Bsucc (r i : Nat) : B r (i+1) = binom i r := by simp [B]

private def Coeff (N : Nat) (D : Int) (c : Vec) :=
  ∀ r < N, c r * (r+1:Nat) * binom (N-1) r = -D * (-2)^r

private def V (N : Nat) (c : Vec) (i j : Nat) : Int :=
  S (fun r => c r * B r i * B r j) N

private theorem cleared (N : Nat) (D : Int) (c : Vec) (hc : Coeff N D c)
    (i j : Nat) (hi : i ≤ N) (hj : j ≤ N) :
    D * N * K N i j = (binom N i:Int) *
      (D*N + 2*(i:Int)*j*V N c i j) := by
  cases i with
  | zero =>
    have p (l : List Int) : coeff l 1 = 1 := by
      induction l with
      | nil => rfl
      | cons a l ih => rw [coeff,c0]; simp [ih]
    simp [K,p,binom]
  | succ i =>
    cases j with
    | zero => rw [zeroK]; grind only
    | succ j =>
      cases N with
      | zero => omega
      | succ n =>
        have term (r : Nat) (hr : r ≤ i) :
            D * ((n+1:Nat):Int) * ((-2:Int)^(r+1) * binom (j+1) (r+1) * binom (n-r) (i-r)) =
              (binom (n+1) (i+1):Int) * (2*((i+1:Nat):Int)*(j+1:Nat)) *
                (c r * B r (i+1) * B r (j+1)) := by
          have a := congrArg (fun n : Nat => (n:Int)) (natBin n i)
          have b := congrArg (fun n : Nat => (n:Int)) (natBin j r)
          have p := congrArg (fun n : Nat => (n:Int)) (useBin n i r (by omega) hr)
          simp only [Int.natCast_mul] at a b p
          have d := hc r (by omega)
          rw [Nat.add_sub_cancel] at d
          rw [Bsucc,Bsucc,Int.pow_succ]
          calc
            _ = 2*((n+1:Nat):Int)*binom (j+1) (r+1)*binom (n-r) (i-r)*
                (-D*(-2)^r) := by grind only
            _ = _ := by
              rw [←d]
              grind only
        have cut : V (n+1) c (i+1) (j+1) =
            S (fun r => c r * B r (i+1) * B r (j+1)) (i+1) := by
          apply cutSum _ _ _ hi
          intro r hr _
          rw [Bsucc,bz _ _ (by omega)]; simp
        rw [expandPos n i _ hi hj,cut,Int.mul_add,Int.mul_add (binom _ _:Int),←Int.mul_assoc (binom _ _:Int) _ (S _ _)]
        unfold S
        rw [←sum_map_mul_left_int,←sum_map_mul_left_int]
        rw [Int.mul_comm (D*_)]
        congr 2
        apply List.map_congr_left
        intro r hr
        exact term r (by rw [List.mem_range] at hr; omega)

private theorem splitTwo (n : Nat) (hp : 0 < n) :
    ∃ v t : Nat, n = 2^v * (2*t+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n%2=0
    · obtain ⟨v,t,e⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨v+1,t,by rw [Nat.pow_succ',Nat.mul_assoc,←e]; omega⟩
    · exact ⟨0,n/2,by simp; omega⟩

private theorem degreeBound (r v : Nat) (div : 2^v ∣ r+1) :
    v ≤ r ∧ (2 ≤ r → r ≠ 3 → 2*r.log2+v ≤ r) := by
  have p := Nat.le_of_dvd (by omega : 0<r+1) div
  have low (n : Nat) : n+1 ≤ 2^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  refine ⟨by have := low v; omega, ?_⟩
  intro hr ne
  let d := r.log2
  have l : 2^d ≤ r := Nat.log2_self_le (by omega)
  have u : r < 2^(d+1) := Nat.lt_log2_self
  have w : v ≤ d+1 := by
    apply Nat.le_of_not_lt
    intro h
    have := Nat.pow_lt_pow_right (by decide : 1<2) (show d+1 < v by omega)
    omega
  change 2*d+v ≤ r
  have tens (n : Nat) (hn : 4 ≤ n) : 3*n+1 ≤ 2^n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : n=3
      · subst n; decide
      rw [Nat.pow_succ]; specialize ih (by omega); omega
  by_cases b : 4 ≤ d
  · have := tens d b; omega
  have steps (t : Nat) (h : t ≤ v) : 2^t ∣ r+1 := Nat.dvd_trans (Nat.pow_dvd_pow _ h) div
  have e1 : v ≥ 1 → 2 ∣ r+1 := steps 1
  have e2 : v ≥ 2 → 4 ∣ r+1 := steps 2
  have e3 : v ≥ 3 → 8 ∣ r+1 := steps 3
  have e4 : v ≥ 4 → 16 ∣ r+1 := steps 4
  have a : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
  rcases a with h|h|h|h <;> rw [h] at l u <;> omega

private def Qualified (N : Nat) (D : Int) (c : Vec) (r : Nat) :=
  c r * (r+1:Nat) * binom (N-1) r = -D * (-2)^r ∧
  (2 ≤ r → r ≠ 3 → (2:Int)^(2*r.log2) ∣ c r)

private theorem makeCoeff (k n : Nat) (hn : n ≤ 2^k) :
    ∃ (D : Int) (c : Vec), D%2=1 ∧ ∀ r < n, Qualified (2^k) D c r := by
  induction n with
  | zero => exact ⟨1,fun _ => 0,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨D,c,hd,hc⟩ := ih (by omega)
    obtain ⟨v,t,e⟩ := splitTwo (n+1) (by omega)
    have pv := degreeBound n v ⟨_,e⟩
    let A : Int := binom (2^k-1) n
    let U : Int := (2*t+1:Nat) * A
    have odd : A%2=1 := by
      have b := binOdd k n (by omega)
      unfold A; omega
    have ou : U%2=1 := by
      unfold U; rw [Int.mul_emod,odd]; omega
    let z := -D*(-1)^n*2^(n-v)
    refine ⟨D*U,fun r => if r=n then z else c r * U, by rw [Int.mul_emod,hd,ou]; decide, ?_⟩
    intro r hr
    unfold Qualified
    dsimp only
    by_cases eq : r=n
    · subst r
      rw [ite_eq_left rfl]
      constructor
      · have p : ((n+1:Nat):Int) = 2^v * ((2*t+1:Nat):Int) := by
          rw [e,Int.natCast_mul,Int.natCast_pow]; rfl
        have u : (-2:Int)^n = (-1)^n * (2^(n-v)*2^v) := by
          rw [←Int.pow_add,Nat.sub_add_cancel pv.1,←Int.mul_pow]; rfl
        rw [p,u]
        unfold z U A
        grind only
      · intro lo ne
        have w := pv.2 lo ne
        refine ⟨-D*(-1)^n * 2^(n-v-2*n.log2),?_⟩
        unfold z
        rw [Int.mul_left_comm, ←Int.pow_add, Nat.add_sub_of_le (show 2*n.log2 ≤ n-v by omega)]
    · rw [ite_eq_right eq]
      obtain ⟨p,d⟩ := hc r (by omega)
      exact ⟨by grind only,fun l u => Int.dvd_mul_of_dvd_left (d l u)⟩

/-! Pascal induction controls all higher basis vectors. The two exceptional
nonconstant vectors have degrees one and three. -/

private theorem shiftStart (a d r : Nat) (hr : r < 2^(d+1)) (pos : 0 < r) :
    (2:Int)^a ∣ (2:Int)^d * binom (2^a) r := by
  suffices e : 2^a ∣ 2^d * binom (2^a) r by
    simpa only [Int.natCast_mul,Int.natCast_pow,show ((2:Nat):Int)=2 from rfl] using
      (Int.natCast_dvd_natCast.mpr e)
  by_cases h : r ≤ 2^a
  · have e := (bn (2^a) r h).resolve_right (by omega)
    obtain ⟨v,t,u⟩ := splitTwo r pos
    have lv : 2^v ≤ r := Nat.le_of_dvd pos ⟨_,u⟩
    have le : v ≤ d := by
      have q := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (Nat.lt_of_le_of_lt lv hr)
      omega
    have cancel (m x : Nat) (w : 2^m ∣ x*(2*t+1)) : 2^m ∣ x := by
      induction m generalizing x with
      | zero => simp
      | succ m ih =>
        rw [Nat.pow_succ'] at w ⊢
        have f := Nat.dvd_trans (Nat.dvd_mul_right _ _) w
        have g := Nat.mod_eq_zero_of_dvd f
        rw [Nat.mul_mod,show (2*t+1)%2=1 by omega,Nat.mul_one] at g
        obtain ⟨y,rfl⟩ := Nat.dvd_of_mod_eq_zero (show x%2=0 by omega)
        rw [Nat.mul_assoc] at w
        exact Nat.mul_dvd_mul_left _ (ih y (Nat.dvd_of_mul_dvd_mul_left (by decide) w))
    apply cancel
    refine ⟨2^(d-v)*binom (2^a-1) (r-1),?_⟩
    rw [Nat.mul_left_comm (2^a),e,u]
    rw [show d=v+(d-v) from (Nat.add_sub_of_le le).symm, Nat.pow_add, Nat.add_sub_cancel_left]
    ac_rfl
  · rw [bz _ _ (by omega),Nat.mul_zero]; exact Nat.dvd_zero _

private theorem stepB (i r : Nat) : B (r+1) (i+1) = B (r+1) i + B r i := by
  cases i with
  | zero => rw [Bsucc,bz _ _ (by omega)]; simp [B,Int.pow_succ]; omega
  | succ i => rw [Bsucc,Bsucc,Bsucc,binom.eq_3,Int.natCast_add]

private theorem startB (a d r : Nat) (hr : r < 2^(d+1)) :
    (2:Int)^a ∣ (2:Int)^d * (B r (2^a) - B r 0) := by
  induction r with
  | zero => simp [B,binom]
  | succ r ih =>
    have e : ((binom (2^a) (r+1)):Int) = B (r+1) (2^a) + B r (2^a) := by
      rw [←stepB,Bsucc]
    have z : B (r+1) 0 = -B r 0 := by simp [B,Int.pow_succ]
    have y := shiftStart a d (r+1) hr (by omega)
    rw [e] at y
    obtain ⟨t,ht⟩ := Int.dvd_sub y (ih (by omega))
    exact ⟨t, by rw [←ht]; grind only⟩

private theorem moveB (a d r i : Nat) (hr : r < 2^(d+1)) :
    (2:Int)^a ∣ (2:Int)^d * (B r (i+2^a) - B r i) := by
  induction i generalizing r with
  | zero => rw [Nat.zero_add]; exact startB _ _ _ hr
  | succ i ih =>
    cases r with
    | zero => simp [B,binom]
    | succ r =>
      rw [show i+1+2^a=i+2^a+1 by omega,stepB,stepB i]
      obtain ⟨t,ht⟩ := Int.dvd_add (ih (r+1) hr) (ih r (by omega))
      exact ⟨t, by rw [←ht]; grind only⟩

private def P (r i : Nat) : Int := 2^r.log2 * B r i

private theorem pMove (a r i : Nat) :
    (2:Int)^a ∣ P r (i+2^a) - P r i := by
  unfold P; rw [←Int.mul_sub]
  exact moveB _ _ _ _ Nat.lt_log2_self

private theorem pEven (r i : Nat) (hr : 2 ≤ r) : 2 ∣ P r i := by
  have p : r.log2 ≠ 0 := by
    intro h
    have u := Nat.lt_log2_self (n:=r)
    rw [h] at u; omega
  unfold P
  obtain ⟨s,e⟩ : ∃ s, r.log2=s+1 := ⟨r.log2-1,by omega⟩
  rw [e, Int.pow_succ', Int.mul_assoc]
  exact Int.dvd_mul_right _ _

private theorem pHigh (a r n : Nat) : (2:Int)^a ∣ P r (2^a*n) - P r 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_add,Nat.mul_one]
    obtain ⟨t,ht⟩ := Int.dvd_add (pMove a r (2^a*n)) ih
    exact ⟨t,by omega⟩

private theorem B1 (i : Nat) : B 1 i = (i:Int)-1 := by
  cases i with
  | zero => rfl
  | succ i => rw [Bsucc,bOne]; omega

private theorem B2 (i : Nat) : 2 * B 2 i = ((i:Int)-1)*(i-2) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [stepB i 1,B1,Int.natCast_succ]; grind only

private theorem B3 (i : Nat) : 6 * B 3 i = ((i:Int)-1)*(i-2)*(i-3) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [stepB i 2,Int.natCast_succ]
    have := B2 i
    grind only

private theorem B3odd (u : Nat) : 3 * B 3 (2*u+1) = 2*(u:Int)*(2*u-1)*(u-1) := by
  have t := B3 (2*u+1)
  rw [Int.natCast_succ,Int.natCast_mul,show ((2:Nat):Int)=2 by rfl] at t
  apply Int.eq_of_mul_eq_mul_left (by decide : (2:Int)≠0)
  grind only

private theorem B3even (u : Nat) : 3 * B 3 (2*u) = (2*(u:Int)-1)*(u-1)*(2*u-3) := by
  have t := B3 (2*u)
  rw [Int.natCast_mul,show ((2:Nat):Int)=2 by rfl] at t
  apply Int.eq_of_mul_eq_mul_left (by decide : (2:Int)≠0)
  grind only

private theorem divThree (m : Nat) (z : Int) (h : (2:Int)^m ∣ 3*z) :
    (2:Int)^m ∣ z := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    obtain ⟨t,ht⟩ := h
    rw [Int.pow_succ',Int.mul_assoc] at ht
    obtain ⟨w,hw⟩ := ih (z/2) ⟨t,by omega⟩
    exact ⟨w,by rw [Int.pow_succ',Int.mul_assoc]; omega⟩

private theorem varO (k : Nat) : good k oz := by
  intro a j _
  simp only [oz,Int.natCast_add,Int.natCast_pow,show ((2:Nat):Int)=2 by rfl,Nat.add_zero,Int.pow_succ]
  exact ⟨1,by grind only⟩

private def Yodd (u : Nat) := B 3 (2*u+1)
private def Xodd (u : Nat) := 2*(u:Int)

private theorem varX (k : Nat) : good k Xodd := by
  intro a j _
  simp only [Xodd,Int.natCast_add,Int.natCast_pow,show ((2:Nat):Int)=2 by rfl,Nat.add_zero,Int.pow_succ]
  exact ⟨1,by grind only⟩

private theorem varY (k : Nat) : good k Yodd := by
  intro a j _
  apply divThree
  unfold Yodd
  rw [Int.mul_sub,B3odd,B3odd]
  simp only [Int.natCast_add,Int.natCast_pow,show ((2:Nat):Int)=2 by rfl,Nat.add_zero,Int.pow_succ]
  let h : Int := 2^a
  exact ⟨6*(j:Int)*j+6*j*h+2*h*h-6*j-3*h+1,by unfold h; grind only⟩

private theorem varP (k r : Nat) : good k (fun u => P r (2*u+1)) := by
  intro a j _
  dsimp only
  rw [show 2*(j+2^a)+1=2*j+1+2^(a+1) by rw [Nat.mul_add,Nat.pow_succ']; omega]
  exact pMove _ _ _

private def C : Tag → Int
  | .base _ => 1
  | .delta _ => 0

private def X (x : Tag) := 2*x.w - C x

private def Y (a : Nat) : Tag → Int
  | .base n => B 3 (2*n)
  | .delta n => (B 3 (2*(2^(a-1)*n)) - B 3 0) / 2^(a-1)

private def T (a r : Nat) : Tag → Int
  | .base n => P r (2*n)
  | .delta n => (P r (2*(2^(a-1)*n)) - P r 0) / 2^(a-1)

private def Aff (a : Nat) (f : Tag → Int) :=
  ∀ n, f (.base (2^(a-1)*n)) = f (.base 0) + 2^(a-1)*f (.delta n)

private theorem affC (a : Nat) : Aff a C := by intro n; simp [C]
private theorem affX (a : Nat) : Aff a X := by
  intro n; simp only [X,Tag.w,C,Int.natCast_mul,Int.natCast_pow,show ((2:Nat):Int)=2 by rfl,
    Int.natCast_zero]; grind only

private theorem affY (a : Nat) : Aff a (Y a) := by
  intro n
  have h : (2:Int)^(a-1) ∣ B 3 (2*(2^(a-1)*n)) - B 3 0 := by
    apply divThree
    rw [Int.mul_sub,B3even,show B 3 0 = -1 by rfl]
    simp only [Int.natCast_mul,Int.natCast_pow,show ((2:Nat):Int)=2 by rfl]
    let t : Int := 2^(a-1)*n
    exact ⟨n*(4*t*t-12*t+11),by unfold t; grind only⟩
  simp only [Y,Nat.mul_zero,Int.mul_ediv_cancel' h]
  omega

private theorem yParity (a : Nat) (x : Tag) : Y a x % 2 = (x.w-C x)%2 := by
  cases x with
  | base n =>
    have h := B3even n
    have u := congrArg (·%2) h
    rw [Int.mul_emod _ (2*(n:Int)-3),Int.mul_emod (2*(n:Int)-1),show (2*(n:Int)-1)%2=1 by omega,show (2*(n:Int)-3)%2=1 by omega,Int.one_mul,Int.mul_one] at u
    simp only [Y,Tag.w,C]
    omega
  | delta n =>
    have b := affY a n
    change B 3 (2*(2^(a-1)*n)) = -1 + 2^(a-1)*Y a (.delta n) at b
    have h := B3even (2^(a-1)*n)
    rw [b,Int.natCast_mul,Int.natCast_pow,show ((2:Nat):Int)=2 by rfl] at h
    let t : Int := 2^(a-1)*n
    have e : 3*Y a (.delta n) = n*(4*t*t-12*t+11) := by
      apply Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (m:=a-1) (by decide : (2:Int)≠0))
      unfold t; grind only
    have f := congrArg (·%2) e
    rw [Int.mul_emod (n:Int),show (4*t*t-12*t+11)%2=1 by rw [Int.mul_assoc]; omega] at f
    change Y a (.delta n)%2 = ((n:Int)-0)%2
    omega

private theorem affT (a r : Nat) (ha : 2 ≤ a) :
    Aff a (T a r) ∧ (2 ≤ r → ∀ t, 2 ∣ T a r t) := by
  have h (n : Nat) :
      ∃ z : Int, P r (2*(2^(a-1)*n)) - P r 0 = 2^(a-1)*(2*z) := by
    obtain ⟨z,hz⟩ := pHigh a r n
    have e : (a-1).succ=a := by omega
    exact ⟨z,by rw [←Nat.mul_assoc,←Nat.pow_succ',e,hz,←Int.mul_assoc,←Int.pow_succ,e]⟩
  constructor
  · intro n
    obtain ⟨z,hz⟩ := h n
    simp only [T,Nat.mul_zero,hz,Int.mul_ediv_cancel_left _ (Int.pow_ne_zero (m:=a-1) (by decide : (2:Int) ≠ 0))]
    omega
  · intro hr t
    cases t with
    | base n => exact pEven _ _ hr
    | delta n =>
      obtain ⟨z,hz⟩ := h n
      simp only [T,hz,Int.mul_ediv_cancel_left _ (Int.pow_ne_zero (m:=a-1) (by decide : (2:Int) ≠ 0))]
      exact ⟨z,rfl⟩

private theorem varScale {k : Nat} (a : Int) {f : Vec} (h : good k f) :
    good k (fun u => a*f u) := by
  intro d j hj
  dsimp
  rw [←Int.mul_sub]
  exact Int.dvd_mul_of_dvd_right (h d j hj)

private theorem varPlus {k e : Nat} {f g : Vec} (h : Varies f (2^(k-1)) e)
    (p : Varies g (2^(k-1)) e) : Varies (fun j => f j + g j) (2^(k-1)) e := by
  intro d j hj
  obtain ⟨t,ht⟩ := Int.dvd_add (h d j hj) (p d j hj)
  exact ⟨t,by dsimp; omega⟩

private theorem varExtra {k : Nat} {f : Vec} (h : good k f) (y : Int) (hy : 2 ∣ y) :
    flat k (fun u => y*f u) := by
  intro d j hj
  dsimp
  rw [←Int.mul_sub,show d+1+1=(d+0+1)+1 by omega,Int.pow_succ,Int.mul_comm _ 2]
  exact Int.mul_dvd_mul hy (h d j hj)

private def HX (u : Nat) := oz u * Xodd u
private def HY (u : Nat) := oz u * Yodd u
private def HP (r u : Nat) := oz u * P r (2*u+1)

private theorem hx (k : Nat) : good k HX := varProd _ _ _ _ (varO k) (varX k)
private theorem hy (k : Nat) : good k HY := varProd _ _ _ _ (varO k) (varY k)
private theorem hp (k r : Nat) : good k (HP r) := varProd _ _ _ _ (varO k) (varP k r)

private def basicF (a : Nat) (D d e : Int) (x : Tag) (u : Nat) : Int :=
  (-D*C x*oz u + d*X x*HX u) + 2*e*Y a x*HY u

private def basicR (a : Nat) (D d e : Int) (x y : Tag) : Int :=
  -D*C x*C y + d*X x*X y + 2*e*Y a x*Y a y

private def basicW (a : Nat) (D d e : Int) (x y : Tag) : Int :=
  basicR a D d e x y / 2

private theorem flatF (k a : Nat) (D d e : Int) (hd : (d+D)%4=0) (n : Nat) :
    flat k (basicF a D d e (.base n)) := by
  refine varPlus (k:=k) ?_ (varExtra (hy k) _ ⟨e*Y a (.base n),by grind only⟩)
  intro t j _
  let x := X (.base n)
  have px : x%2=1 := by unfold x X; simp [C]
  let q : Int := 2^t
  have pe : (d*x)%2=D%2 := by rw [Int.mul_emod,px]; omega
  have u : d*x-D=2*((d*x-D)/2) := by omega
  refine ⟨(d*x-D)/2+d*x*(2*j+q),?_⟩
  simp only [HX,oz,Xodd,C,Int.natCast_add,Int.natCast_pow,show ((2:Nat):Int)=2 by rfl,Int.pow_succ]
  unfold q; unfold x at *
  grind only

private theorem basicRpar (a : Nat) (D d e : Int) (hD : D%2=1)
    (hd : (d+D)%4=0) (he : e%2=1) (x y : Tag) :
    ∃ z : Int, basicR a D d e x y = 2*x.w*y.w + 4*z := by
  have h0 : 4 ∣ (d-D+2)*C x*C y := Int.dvd_mul_of_dvd_left
    (Int.dvd_mul_of_dvd_left (show 4 ∣ d-D+2 by omega))
  have h1 : 4 ∣ 2*(d+1)*(x.w*C y+C x*y.w) := Int.dvd_mul_of_dvd_left (show 4 ∣ 2*(d+1) by omega)
  let T := (x.w-C x)*(y.w-C y)
  have u1 : e*Y a x*Y a y%2=T%2 := by
    unfold T
    rw [Int.mul_emod,Int.mul_emod e,he,yParity,yParity,Int.one_mul,Int.mul_emod (x.w-C x)]
    simp
  have h2 : 4 ∣ 2*(e*Y a x*Y a y-T) := by omega
  obtain ⟨z,hz⟩ := Int.dvd_add (Int.dvd_sub h0 h1) h2
  unfold T at hz
  exact ⟨z+d*x.w*y.w,by unfold basicR X; grind only⟩

private theorem halfR (a : Nat) (D d e : Int) (hD : D%2=1) (hd : (d+D)%4=0)
    (he : e%2=1) (x y : Tag) :
    2*basicW a D d e x y = basicR a D d e x y := by
  obtain ⟨z,hz⟩ := basicRpar a D d e hD hd he x y
  unfold basicW
  rw [Int.mul_assoc 2] at hz
  omega

private def scale (z : Int) (f : Vec) : Vec := fun u => z*f u

private def basicKernel (k a : Nat) (D d e : Int) (hD : D%2=1)
    (hd : (d+D)%4=0) (he : e%2=1) : Kernel k a where
  D := D
  odd := hD
  cs := [(scale d HX,HX),(scale (2*e) HY,HY)]
  valid := by
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · exact ⟨varScale _ (hx k),hx k,by simp [scale,HX,Xodd],rfl⟩
    · exact ⟨varScale _ (hy k),hy k,by simp [scale,HY,Yodd,B,binom],rfl⟩
  F := basicF a D d e
  W := basicW a D d e
  Fgood := fun t => varPlus (k:=k)
    (varPlus (k:=k) (varScale _ (varO k)) (varScale _ (hx k))) (varScale _ (hy k))
  Fflat := flatF k a D d e hd
  Fodd := by
    intro n
    simp [basicF,C,HX,HY,Xodd,Yodd,B,binom,oz]; omega
  Wpar := by
    intro x y
    obtain ⟨z,hz⟩ := basicRpar a D d e hD hd he x y
    rw [Int.mul_assoc 2] at hz
    have := halfR a D d e hD hd he x y
    omega
  Wsym := by
    intro x y
    unfold basicW
    congr 1
    unfold basicR; grind only
  Fdiff := by
    intro n u
    unfold basicF
    rw [affC a n,affX a n,affY a n]
    grind only
  Wdiff := by
    intro n x
    apply Int.eq_of_mul_eq_mul_left (by decide : (2:Int)≠0)
    rw [Int.mul_add,Int.mul_left_comm 2 (2^(a-1)),halfR _ _ _ _ hD hd he,
      halfR _ _ _ _ hD hd he,halfR _ _ _ _ hD hd he]
    unfold basicR
    rw [affC a n,affX a n,affY a n]
    grind only

private structure Covers (b : Kernel k a) (M : Mat) : Prop where
  sym : ∀ i j, M i j = M j i
  oo : ∀ u v, -b.D*oz u*oz v + dot b.cs u v = oz u*oz v*M (2*u+1) (2*v+1)
  oe : ∀ u n, b.F (.base n) u = oz u*M (2*u+1) (2*n)
  ee : ∀ m n, 2*b.W (.base m) (.base n) = M (2*m) (2*n)

private def basicM (D d e : Int) : Mat :=
  fun i j => -D + d*B 1 i*B 1 j + 2*e*B 3 i*B 3 j

private theorem basicCov (k a : Nat) (D d e : Int) (hD : D%2=1)
    (hd : (d+D)%4=0) (he : e%2=1) :
    Covers (basicKernel k a D d e hD hd he) (basicM D d e) := by
  constructor
  · intro i j; unfold basicM; grind only
  · intro u v
    simp only [basicKernel,dot,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      basicM,scale,HX,HY,Xodd,Yodd,B1,Int.natCast_succ,Int.natCast_mul,show ((2:Nat):Int)=2 by rfl]
    grind only
  · intro u n
    simp only [basicKernel,basicF,C,X,Y,Tag.w,basicM,HX,HY,Xodd,Yodd,B1,Int.natCast_succ,
      Int.natCast_mul,show ((2:Nat):Int)=2 by rfl]
    grind only
  · intro m n
    simp only [basicKernel,halfR a D d e hD hd he,basicR,C,X,Y,Tag.w,basicM,B1,
      Int.natCast_mul,show ((2:Nat):Int)=2 by rfl]
    grind only

private def extend (b : Kernel k a) (r : Nat) (z : Int) (ha : 2 ≤ a) (hr : 2 ≤ r) :
    Kernel k a where
  D := b.D
  odd := b.odd
  cs := (scale z (HP r),HP r) :: b.cs
  valid := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · have ep : 2 ∣ HP r 0 := Int.dvd_mul_of_dvd_right (pEven _ _ hr)
      have eq : 2 ∣ scale z (HP r) 0 := Int.dvd_mul_of_dvd_right ep
      exact ⟨varScale _ (hp k _),hp k _,Int.emod_eq_zero_of_dvd eq,Int.emod_eq_zero_of_dvd ep⟩
    · exact b.valid c hc
  F := fun x u => b.F x u + z*T a r x*HP r u
  W := fun x y => b.W x y + z*(T a r x/2)*T a r y
  Fgood := fun t => varPlus (k:=k) (b.Fgood t) (varScale _ (hp k _))
  Fflat := fun n => varPlus (k:=k) (b.Fflat n) (varExtra (hp k _) _
    (Int.dvd_mul_of_dvd_right ((affT a r ha).2 hr (.base n))))
  Fodd := by
    intro n
    have h := b.Fodd n
    have e : 2 ∣ z*T a r (.base n)*HP r 0 :=
      Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right ((affT a r ha).2 hr _))
    omega
  Wpar := by
    intro x y
    have h := b.Wpar x y
    have d : 2 ∣ z*(T a r x/2)*T a r y := Int.dvd_mul_of_dvd_right ((affT a r ha).2 hr _)
    omega
  Wsym := by
    intro x y
    rw [b.Wsym x y]
    have s := Int.mul_ediv_cancel' ((affT a r ha).2 hr x)
    have t := Int.mul_ediv_cancel' ((affT a r ha).2 hr y)
    grind only
  Fdiff := by
    intro n u
    rw [b.Fdiff,(affT a r ha).1 n]; grind only
  Wdiff := by
    intro n x
    rw [b.Wdiff]
    have w := (affT a r ha).1 n
    have s := Int.mul_ediv_cancel' ((affT a r ha).2 hr (.base (2^(a-1)*n)))
    have t := Int.mul_ediv_cancel' ((affT a r ha).2 hr (.base 0))
    have u := Int.mul_ediv_cancel' ((affT a r ha).2 hr (.delta n))
    have e : T a r (.base (2^(a-1)*n))/2 =
        T a r (.base 0)/2 + 2^(a-1)*(T a r (.delta n)/2) := by
      apply Int.eq_of_mul_eq_mul_left (by decide : (2:Int)≠0)
      grind only
    rw [e]; grind only

private theorem extendCov {b : Kernel k a} {M : Mat} (h : Covers b M)
    (r : Nat) (z : Int) (ha : 2 ≤ a) (hr : 2 ≤ r) :
    Covers (extend b r z ha hr) (fun i j => M i j + z*P r i*P r j) := by
  constructor
  · intro i j
    rw [h.sym i j]; grind only
  · intro u v
    change -b.D*oz u*oz v + (scale z (HP r) u * HP r v + dot b.cs u v) = _
    have e := h.oo u v
    unfold scale HP; grind only
  · intro u n
    change b.F (.base n) u + z*P r (2*n)*HP r u = _
    rw [h.oe]; unfold HP; grind only
  · intro m n
    change 2*(b.W (.base m) (.base n) + z*(P r (2*m)/2)*P r (2*n)) = _
    rw [Int.mul_add,h.ee]
    have := Int.mul_ediv_cancel' (pEven r (2*m) hr)
    grind only

private theorem special (k : Nat) (hk : 2 ≤ k) (D : Int) (c : Vec) (hD : D%2=1)
    (hc : Coeff (2^k) D c) :
    c 0 = -D ∧ (c 1 + D)%4=0 ∧ ∃ e : Int, c 3=2*e ∧ e%2=1 := by
  have l : 4 ≤ 2^k := Nat.pow_le_pow_right (n:=2) (i:=2) (by decide) hk
  have z := hc 0 (by omega)
  have x := hc 1 (by omega)
  have y := hc 3 (by omega)
  have q : 4 ∣ 2^k := Nat.pow_dvd_pow 2 hk
  constructor
  · simpa [binom] using z
  constructor
  · rw [bOne] at x
    have r : c 1 * ((2^k-1:Nat):Int) = D := by
      change c 1 * 2 * ((2^k-1:Nat):Int) = -D * (-2) at x
      grind only
    have d := congrArg (·%4) r
    rw [Int.mul_emod,show ((2^k-1:Nat):Int)%4=3 by omega] at d
    omega
  · let A : Int := binom (2^k-1) 3
    have p : A%2 = 1 := by have := binOdd k 3 (by omega); unfold A; omega
    change c 3 * 4 * A = -D * (-8) at y
    have f : c 3 * A = 2*D := by grind only
    have m := congrArg (·%2) f
    rw [Int.mul_emod,p,Int.mul_one] at m
    have g : c 3 = 2*(c 3/2) := by omega
    have w : c 3/2*A = D := by rw [g,Int.mul_assoc] at f; omega
    have u := congrArg (·%2) w
    rw [Int.mul_emod,p,Int.mul_one] at u
    exact ⟨_,g,by omega⟩

private theorem initial (k a : Nat) (ha : 2 ≤ a) (hk : 2*a ≤ k)
    (D : Int) (c : Vec) (hD : D%2=1) (hc : ∀ r < 2^k, Qualified (2^k) D c r) :
    ∃ b : Kernel k a, b.D = D ∧ Covers b (V 4 c) := by
  have l : 4 ≤ 2^k := Nat.pow_le_pow_right (n:=2) (i:=2) (by decide) (by omega)
  obtain ⟨e0,e1,e,e3,he⟩ := special k (by omega) D c hD (fun r h => (hc r h).1)
  obtain ⟨z,hz⟩ := (hc 2 (by omega)).2 (by decide) (by decide)
  let b := basicKernel k a D (c 1) e hD e1 he
  refine ⟨extend b 2 z ha (by decide),rfl,?_⟩
  have m : V 4 c = fun i j => basicM D (c 1) e i j + z*P 2 i*P 2 j := by
    funext i j
    have u (t) : B 0 t = 1 := by simp [B,binom]
    change c 2 = 4*z at hz
    unfold V
    rw [show 4=0+1+1+1+1 by rfl,stepS,stepS,stepS,stepS]
    change 0 + c 0 * B 0 i * B 0 j + c 1 * B 1 i * B 1 j +
      c 2 * B 2 i * B 2 j + c 3 * B 3 i * B 3 j = _
    rw [u,u,e0,hz,e3]
    unfold basicM P
    rw [show (2:Nat).log2=1 by decide,Int.pow_one]
    grind only
  rw [m]
  exact extendCov (basicCov k a D (c 1) e hD e1 he) _ z ha _

private theorem assemble (k a : Nat) (ha : 2 ≤ a) (hk : 2*a ≤ k)
    (D : Int) (c : Vec) (hD : D%2=1) (hc : ∀ r < 2^k, Qualified (2^k) D c r)
    (n : Nat) (lo : 4 ≤ n) (hi : n ≤ 2^k) :
    ∃ b : Kernel k a, b.D = D ∧ Covers b (V n c) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n+1 = 4
    · rw [h]; exact initial _ _ ha hk _ _ hD hc
    obtain ⟨b,bD,bM⟩ := ih (by omega) (by omega)
    obtain ⟨z,hz⟩ := (hc n (by omega)).2 (by omega) (by omega)
    refine ⟨extend b n z ha (by omega),bD,?_⟩
    have m : V (n+1) c = fun i j => V n c i j + z*P n i*P n j := by
      funext i j
      unfold V
      rw [stepS,hz,show 2*n.log2=n.log2+n.log2 by omega, Int.pow_add]
      unfold P
      grind only
    rw [m]
    exact extendCov bM n z ha _

private theorem rawEq (b : Kernel k a) (M : Mat) (h : Covers b M) (i j : Nat) :
    b.raw i j = b.c + (i:Int)*j*M i j := by
  unfold Kernel.raw
  have hodd (t : Nat) (p : t%2=1) : t=2*(t/2)+1 := by omega
  have heven (t : Nat) (p : t%2≠1) : t=2*(t/2) := by omega
  have e (t : Nat) (p : t%2=1) : oz (t/2)=t := by unfold oz; omega
  by_cases x : i%2=1 <;> by_cases y : j%2=1
  · rw [ite_eq_left x,ite_eq_left y,h.oo,e i x,e j y,←hodd i x,←hodd j y]
  · rw [ite_eq_left x,ite_eq_right y,h.oe,e i x,←hodd i x,←heven j y]
    grind only
  · rw [ite_eq_right x,ite_eq_left y,h.oe,e j y,←hodd j y,←heven i x,h.sym j i]
    grind only
  · rw [ite_eq_right x,ite_eq_right y,Int.mul_assoc _ 2,h.ee,←heven i x,←heven j y]

end Build

open Build in
theorem kernel_exists (k a : Nat) (ha : 2 ≤ a) (hk : 2*a ≤ k) :
    ∃ b : Kernel k a, b.Rep := by
  have l : 4 ≤ 2^k := Nat.pow_le_pow_right (n:=2) (i:=2) (by decide) (by omega)
  obtain ⟨D,c,hD,hc⟩ := makeCoeff k (2^k) (Nat.le_refl _)
  obtain ⟨b,hb,hM⟩ := assemble k a ha hk D c hD hc (2^k) l (Nat.le_refl _)
  refine ⟨b,?_⟩
  intro i j hi hj
  have e := cleared (2^k) D c (fun r hr => (hc r hr).1) i j hi hj
  have u : D*((2^k:Nat):Int) = 2*b.c := by
    unfold Kernel.c
    rw [hb,Int.natCast_pow,show ((2:Nat):Int)=2 by rfl,Int.mul_left_comm,←Int.pow_succ',
      show k-1+1=k by omega]
  rw [u] at e
  rw [rawEq b _ hM]
  apply Int.eq_of_mul_eq_mul_left (by decide : (2:Int)≠0)
  grind only

end Krawtchouk.Odd.Family
namespace Krawtchouk.Odd.Family
open Krawtchouk.More
set_option maxHeartbeats 3000000

inductive Vtx where
| raw (n : Nat)
| C
| E (x : Tag)
| O (u : Nat)
deriving DecidableEq, Repr

structure Params where
  a : Nat
  b : Nat
  ha : 2 ≤ a
  hb : b ≤ 1

namespace Params
def k (p : Params) := 2*p.a+p.b
def N (p : Params) := 2^p.k
def A (p : Params) := 2^(p.k-1)
def Q (p : Params) := 2^p.a
def L (p : Params) := 2^(p.a+p.b)
def H (p : Params) := p.N - (p.a+1)*p.L
def lead (p : Params) (m : Nat) := m=p.Q ∨ m=p.L
def baseExp (p : Params) (m : Nat) := p.H+p.a*(p.L-m)
end Params

/-- One term in the even-index expansion on one side of the matrix.
The weight w contains 2^e, m counts omitted positive even labels, and
xs lists the remaining even arguments. Index zero is always omitted. -/
structure Term where
  w : Int
  m : Nat
  xs : List Tag
  e : Nat

def Term.vs (x : Term) := List.replicate (x.m+1) Vtx.C ++ x.xs.map Vtx.E
def Normal (xs : List Tag) := (∀ x ∈ xs, ∃ j, x = Tag.base j) ∧
   2 ∣ (xs.map Tag.w).sum

def WeightBound (p : Params) (x : Term) := x.m+x.xs.length=p.A ∧ (2:Int)^x.e ∣ x.w ∧
    ∃ r g : Nat, r ≤ x.m ∧ x.m ≤ p.L+r ∧
    x.e + p.a*x.m ≥ p.N - p.L + r + g ∧
    (x.m=0 → 1 ≤ g) ∧
    (∀ v, Exact ((p.L-x.m+r:Nat):Int) v → x.m ≤ p.L →
      min (p.a-1) (p.a+p.b-1-v) ≤ g) ∧
    (p.lead x.m → r=0 → x.e=p.baseExp x.m ∨ p.a-1 ≤ g)

def LeadingTerm (p : Params) (m : Nat) (x : Term) :=
  WeightBound p x ∧ x.m=m ∧ x.e=p.baseExp m ∧ Exact x.w x.e ∧ Normal x.xs

def RemainderTerm (p : Params) (x : Term) :=
  WeightBound p x ∧ (p.lead x.m → p.baseExp x.m < x.e)

def Expansion (p : Params) (ts : List Term) :=
  ∃ u v tail, LeadingTerm p p.Q u ∧ LeadingTerm p p.L v ∧
    ts = u :: (if p.b=0 then tail else v::tail) ∧ (∀ x ∈ tail, RemainderTerm p x)

def Multilin (p : Params) (f : List Vtx → Int) :=
  (∀ u v, u.Perm v → f u=f v) ∧
  (∀ i l, f (.raw i::l) = f (.C::l) + (2*i:Int)*f (.E (.base i)::l)) ∧
  (∀ j l, f (.E (.base (2^(p.a-1)*j))::l) =
     f (.E (.base 0)::l) + 2^(p.a-1)*f (.E (.delta j)::l))

def sides (p : Params) := (List.range (p.A+1)).map Vtx.raw

def Params.S (p : Params) : Nat := 3*p.N - (3+p.b)*p.Q - 1 + (p.k-2)
def Params.T (p : Params) : Nat := p.S+p.b
def facI : Nat → Int
  | 0 => 1
  | n+1 => (n+1:Int)*facI n
def vf (n : Nat) := n - bits n
def AdmissibleTerm (p : Params) (x : Term) := WeightBound p x ∧
  (p.lead x.m → p.baseExp x.m < x.e ∨ Normal x.xs)

open scoped Classical

/-! ## Grouping the even labels on one side

Each selected low label has a known valuation at most a-1.  For the high
labels the undifferenced terms must first be collected by degree. -/

namespace Side

private def vals (n : Nat) := (List.range n).map Nat.succ
private def hi (h n : Nat) := (vals n).map fun j => 2^h*j

private theorem alternate (n : Nat) :
    (vals (2*n)).Perm (((List.range n).map fun j => 2*j+1) ++
      ((vals n).map fun j => 2*j)) := by
  unfold vals
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, List.range_succ (n:=2*n+1),
      List.range_succ (n:=2*n), List.range_succ (n:=n)]
    simp only [List.map_append, List.map_cons, List.map_nil,
      show 2*n.succ=2*n+1+1 by omega, ← List.append_assoc]
    apply List.Perm.append_right
    apply (ih.append_right [2*n+1]).trans
    rw [List.append_assoc,List.append_assoc]
    apply List.Perm.append_left
    exact List.perm_middle.trans (by rw [List.append_nil]; exact .refl _)

private inductive Low (h : Nat) : List Nat → Nat → Prop where
  | nil : Low h [] 0
  | cons {i : Nat} {l : List Nat} {e u : Nat} (b : u ≤ h)
      (d : Exact (2*i:Int) u) (t : Low h l e) : Low h (i::l) (u+e)

private theorem doubled {h e : Nat} {l : List Nat} (t : Low h l e) :
    Low (h+1) (l.map (fun j => 2*j)) (e+l.length) := by
  induction t with
  | nil => exact .nil
  | @cons i l e u b d _ ih =>
    rw [List.map_cons,List.length_cons,show u+e+(l.length+1)=u+1+(e+l.length) by omega]
    refine .cons (by omega) ?_ ih
    obtain ⟨z,hz⟩ := d
    exact ⟨z, by rw [Int.natCast_mul, show ((2:Nat):Int) = 2 by rfl, hz, Int.pow_succ]; grind only⟩

private theorem prepend_odds (h e : Nat) (l s : List Nat) (t : Low (h+1) l e) :
    Low (h+1) ((s.map fun j => 2*j+1) ++ l) (s.length+e) := by
  induction s with
  | nil => simp [t]
  | cons i s ih =>
    rw [List.map_cons,List.cons_append,List.length_cons,
        show s.length+1+e=1+(s.length+e) by omega]
    refine .cons (by omega) ⟨i,?_⟩ ih
    simp

private def sw (l : List Nat) := (l.map (fun i : Nat => (i:Int))).sum

private theorem even_sum (s l : List Nat) (d : 2 ∣ s.length) :
    2 ∣ sw ((s.map (fun j => 2*j+1)) ++ (l.map (fun j => 2*j))) := by
  have h (s : List Nat) : sw (s.map (fun j => 2*j+1))%2=(s.length:Int)%2 := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      simp only [sw, List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
        Int.natCast_mul, Int.natCast_one, show ((2:Nat):Int) = 2 by rfl] at *
      omega
  have b (l : List Nat) : 2 ∣ sw (l.map (fun j => 2*j)) := by
    induction l with
    | nil => exact Int.dvd_zero _
    | cons i l ih =>
      simp only [sw, List.map_cons, List.sum_cons, Int.natCast_mul, show ((2:Nat):Int) = 2 by rfl] at *
      omega
  have r := h s
  have q := b l
  unfold sw at *
  rw [List.map_append,List.sum_append]
  omega

private theorem classify (h L : Nat) (d : 2 ∣ L) :
    ∃ l e, (vals (2^h*L)).Perm (l ++ hi h L) ∧ Low h l e ∧ 2 ∣ sw l ∧
      e + (h+2)*L = 2*(2^h*L) := by
  induction h with
  | zero =>
    refine ⟨[],0,?_,.nil,Int.dvd_zero _,?_⟩
    · simp [hi]
    · simp
  | succ h ih =>
    obtain ⟨l,e,pm,t,_,eq⟩ := ih
    let n := 2^h*L
    have ln : l.length+L=n := by
      simpa [vals,hi,n] using pm.length_eq.symm
    have dn : 2 ∣ n := Nat.dvd_mul_left_of_dvd d _
    have split : 2^(h+1)*L=2*n := by
      rw [Nat.pow_succ, Nat.mul_comm (2^h), Nat.mul_assoc]
    rw [split]
    refine ⟨((List.range n).map fun j => 2*j+1) ++ (l.map fun j => 2*j),
      n+(e+l.length), (alternate n).trans ?_,?_,even_sum _ _ (by simpa),?_⟩
    · rw [List.append_assoc]
      apply List.Perm.append_left
      have hp := pm.map (fun j => 2*j)
      simpa only [List.map_append, hi, List.map_map, Function.comp_def, ← Nat.mul_assoc,
        Nat.pow_succ, Nat.mul_comm 2 (2^h)] using hp
    · simpa using prepend_odds _ _ _ (List.range n) (doubled t)
    · rw [show h.succ+2=h+2+1 by omega, Nat.add_mul,Nat.one_mul]
      unfold n at *
      omega

private theorem exact_mul {x y : Int} {u v : Nat} (h : Exact x u) (g : Exact y v) :
    Exact (x*y) (u+v) := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := g
  exact ⟨2*s*t+s+t, by rw [hs,ht,Int.pow_add]; grind only⟩

private theorem exact_dvd {x : Int} {u : Nat} (h : Exact x u) : (2:Int)^u ∣ x := by
  obtain ⟨s,hs⟩ := h
  exact ⟨_,hs⟩

private theorem dvd_mul {x y : Int} {u v : Nat} (h : (2:Int)^u ∣ x) (g : (2:Int)^v ∣ y) :
    (2:Int)^(u+v) ∣ x*y := by
  rw [Int.pow_add]
  exact Int.mul_dvd_mul h g

private def vs (x : Term) := List.replicate x.m Vtx.C ++ x.xs.map Vtx.E
private abbrev Func := List Vtx → Int
private def eval (ts : List Term) (f : Func) := (ts.map (fun x => x.w * f (vs x))).sum
private def shift (f : Func) (v : Vtx) : Func := fun l => f (v :: l)

private theorem shift_ok {p : Params} {f : Func} (h : Multilin p f) (v : Vtx) :
    Multilin p (shift f v) := by
  have r (w : Vtx) (l : List Vtx) : shift f v (w::l) = f (w::v::l) :=
    h.1 _ _ (.swap _ _ _)
  exact ⟨fun _ _ pm => h.1 _ _ (.cons _ pm),
    fun i l => by rw [r,r,r,h.2.1], fun j l => by rw [r,r,r,h.2.2]⟩

private def skipTag (x : Term) : Term := { x with m := x.m+1 }
private def useTag (b : Int) (u : Nat) (j : Tag) (x : Term) : Term :=
  ⟨b*x.w, x.m, j::x.xs, u+x.e⟩

private theorem eval_join (ts us : List Term) (f : Func) :
    eval (ts++us) f = eval ts f + eval us f := by
  simp [eval]

private theorem eval_cons (x : Term) (xs : List Term) (f : Func) :
    eval (x::xs) f = x.w * f (vs x) + eval xs f := by
  simp [eval]

private theorem eval_skipTag (ts : List Term) (f : Func) :
    eval (ts.map skipTag) f = eval ts (shift f .C) := by
  simp [eval, skipTag, shift, vs, List.replicate_succ, Function.comp_def]

private theorem eval_use {p : Params} {f : Func} (h : Multilin p f)
    (b : Int) (u : Nat) (j : Tag) (ts : List Term) :
    eval (ts.map (useTag b u j)) f = b * eval ts (shift f (.E j)) := by
  induction ts with
  | nil => simp [eval]
  | cons x xs ih =>
    rw [List.map_cons,eval_cons,eval_cons,ih,Int.mul_add]
    have e : f (vs (useTag b u j x)) = shift f (.E j) (vs x) := by
      apply h.1
      simp only [vs,useTag,List.map_cons]
      exact List.perm_middle
    rw [e]
    exact congrArg (· + b * eval xs (shift f (.E j))) (Int.mul_assoc _ _ _)

private def UnitLow (l : List Nat) (e : Nat) (x : Term) :=
  x.m=0 ∧ x.xs=l.map Tag.base ∧ x.e=e ∧ Exact x.w e

private def OtherLow (h n e : Nat) (x : Term) :=
  0<x.m ∧ x.m+x.xs.length=n ∧ e ≤ x.e+h*x.m ∧ (2:Int)^x.e ∣ x.w

private theorem low_sum (p : Params) {l : List Nat} {e : Nat} (t : Low (p.a-1) l e) :
    ∃ x xs, UnitLow l e x ∧ (∀ y ∈ xs, OtherLow (p.a-1) l.length e y) ∧
      ∀ f, Multilin p f → f (l.map Vtx.raw) = eval (x::xs) f := by
  induction t with
  | nil =>
    refine ⟨⟨1,0,[],0⟩,[],⟨rfl,rfl,rfl,⟨0,rfl⟩⟩,by simp,?_⟩
    intro f _
    simp [eval, vs]
  | @cons i l e u b d _ ih =>
    obtain ⟨x,xs,⟨xm,xx,xe,xw⟩,hx,eq⟩ := ih
    let r := useTag (2*i) u (.base i)
    refine ⟨r x, xs.map r ++ (x::xs).map skipTag,
      ⟨xm, by simp [r,useTag,xx], by simp [r,useTag,xe], exact_mul d xw⟩,?_,?_⟩
    · intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
        obtain ⟨m,n,a,c⟩ := hx _ hz
        exact ⟨m,by simp [r,useTag]; omega,by dsimp [r,useTag]; omega,dvd_mul (exact_dvd d) c⟩
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
        rcases List.mem_cons.mp hz with rfl|hz
        · simp only [OtherLow,skipTag,List.length_cons,xm,xx,xe,List.length_map,Nat.zero_add,Nat.mul_one]
          exact ⟨by omega,by omega,by omega,exact_dvd xw⟩
        · obtain ⟨_,n,a,c⟩ := hx _ hz
          simp only [OtherLow,skipTag,List.length_cons,Nat.mul_add,Nat.mul_one]
          exact ⟨by omega,by omega,by omega,c⟩
    · intro f h
      rw [List.map_cons,h.2.1]
      change shift f .C (l.map Vtx.raw) + (2*i:Int)*shift f (.E (.base i)) (l.map Vtx.raw) = _
      rw [eq _ (shift_ok h .C),eq _ (shift_ok h (.E (.base i)))]
      change eval (x::xs) (shift f .C) + (2*i:Int)*eval (x::xs) (shift f (.E (.base i))) =
        eval (((x::xs).map r) ++ (x::xs).map skipTag) f
      unfold r
      rw [eval_join,eval_skipTag,eval_use h,Int.add_comm]

private theorem elem_zero (n : Nat) : elementary n 0 = 1 := by
  have aux (l : List Int) : coeff l 1 = 1 := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [coeff,c0,ih]
  exact aux _

private theorem elem_rec (n t : Nat) :
    elementary (n+1) (t+1) = elementary n (t+1) + (n+1:Int) * elementary n t := by
  unfold elementary
  rw [List.range_succ, List.map_append,List.map_cons,List.map_nil,
      permC _ _ List.perm_append_comm]
  exact coeff.eq_3 _ _ _

private theorem elem_tail (n : Nat) : elementary n (n+1) = 0 :=
  coeff_tail_zero _ _ (by simp)

private theorem sum_update (g h f : Nat → Int) (c : Int) (n : Nat)
    (first : f 0=g 0) (last : g (n+1)=0)
    (mid : ∀ t, t≤n → f (t+1)=g (t+1)+c*h t) :
    ((List.range (n+1+1)).map f).sum = ((List.range (n+1)).map g).sum +
      c*((List.range (n+1)).map h).sum := by
  have aux (t : Nat) (ht : t≤n+1) : ((List.range (t+1)).map f).sum =
      ((List.range (t+1)).map g).sum + c*((List.range t).map h).sum := by
    induction t with
    | zero => simp [first]
    | succ t ih =>
      rw [List.range_succ (n:=t+1)]
      simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
        List.sum_nil, Int.add_zero,ih (by omega),mid t (by omega)]
      rw [List.range_succ (n:=t)]
      simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
        List.sum_nil, Int.add_zero]
      grind only
  rw [aux _ (by omega),List.range_succ (n:=n+1)]
  simp [last]

private def pureHigh (p : Params) (n t : Nat) : Term :=
  ⟨2^(p.a*t)*elementary n t,n-t,List.replicate t (.base 0),p.a*t⟩
private def table (p : Params) (n : Nat) := (List.range (n+1)).map (pureHigh p n)
private def coeffHi (p : Params) (n : Nat) : Int := 2^p.a*(n+1:Int)

private theorem step_table {p : Params} {f : Func} (h : Multilin p f) (n : Nat) :
    eval (table p (n+1)) f = eval (table p n) (shift f .C) +
      coeffHi p n * eval (table p n) (shift f (.E (.base 0))) := by
  simp only [eval,table,List.map_map,Function.comp_def]
  apply sum_update
  · simp [pureHigh,vs,shift,elem_zero,List.replicate_succ]
  · simp [pureHigh,elem_tail]
  · intro t ht
    have s : f (vs (pureHigh p (n+1) (t+1))) =
        shift f (.E (.base 0)) (vs (pureHigh p n t)) := by
      apply h.1
      simp only [vs,pureHigh,Nat.add_sub_add_right,List.replicate_succ,List.map_cons]
      exact List.perm_middle
    by_cases e : t=n
    · subst t
      rw [s]
      simp only [pureHigh,elem_rec,elem_tail, Int.mul_zero, Int.zero_add,Int.zero_mul,
        coeffHi,Nat.mul_add,Nat.mul_one,Int.pow_add]
      grind only
    · have r : f (vs (pureHigh p (n+1) (t+1))) =
          shift f .C (vs (pureHigh p n (t+1))) := by
        simp only [pureHigh,vs,shift,show n+1-(t+1)=n-(t+1)+1 by omega,List.replicate_succ,
          List.cons_append]
      rw [←s,←r]
      simp only [pureHigh,elem_rec,coeffHi,Nat.mul_add,Nat.mul_one,Int.pow_add]
      grind only

private def HBound (p : Params) (n g : Nat) (x : Term) :=
  x.m+x.xs.length=n ∧ x.e=p.a*x.xs.length+g ∧ (2:Int)^x.e ∣ x.w

private theorem table_bound (p : Params) (n : Nat) (x : Term) (hx : x ∈ table p n) :
    HBound p n 0 x := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  have lt := List.mem_range.mp ht
  simp only [HBound,pureHigh,List.length_replicate,Nat.add_zero]
  exact ⟨by omega,trivial,Int.dvd_mul_right _ _⟩

private theorem use_bound (p : Params) (n g r : Nat) (x : Term) (hx : HBound p n g x)
    (b : Int) (hb : (2:Int)^(p.a+r) ∣ b) (j : Tag) :
    HBound p (n+1) (g+r) (useTag b (p.a+r) j x) := by
  obtain ⟨ln,e,d⟩ := hx
  simp only [HBound,useTag,List.length_cons,Nat.mul_add,Nat.mul_one]
  exact ⟨by omega,by omega,dvd_mul hb d⟩

private theorem high_step {p : Params} {f : Func} (h : Multilin p f) (n : Nat) :
    f ((hi (p.a-1) (n+1)).map Vtx.raw) =
      shift f .C ((hi (p.a-1) n).map Vtx.raw) +
      coeffHi p n * shift f (.E (.base 0)) ((hi (p.a-1) n).map Vtx.raw) +
      (coeffHi p n * 2^(p.a-1)) * shift f (.E (.delta (n+1))) ((hi (p.a-1) n).map Vtx.raw) := by
  have r : hi (p.a-1) (n+1) = hi (p.a-1) n ++ [2^(p.a-1)*(n+1)] := by
    simp [hi,vals,List.range_succ]
  have e : (2*↑(2^(p.a-1)*(n+1):Nat):Int) = coeffHi p n := by
    have a := p.ha
    simp [coeffHi]
    rw [← Int.mul_assoc,Int.mul_comm 2,←Int.pow_succ,show (p.a-1).succ=p.a by omega]
  rw [r,List.map_append,List.map_cons,List.map_nil,h.1 _ _ List.perm_append_comm,
      List.cons_append,List.nil_append,h.2.1,h.2.2,e]
  unfold shift
  grind only

private theorem high_sum (p : Params) (n : Nat) :
    ∃ ts, (∀ x ∈ ts, ∃ g, p.a-1 ≤ g ∧ HBound p n g x) ∧
      ∀ f, Multilin p f →
        f ((hi (p.a-1) n).map Vtx.raw) = eval (table p n) f + eval ts f := by
  induction n with
  | zero =>
    refine ⟨[],by simp,?_⟩
    intro f _
    simp [table,eval,pureHigh,elem_zero,hi,vals,vs]
  | succ n ih =>
    obtain ⟨ts,ht,eq⟩ := ih
    let c := coeffHi p n
    let d := p.a-1
    let old := table p n ++ ts
    refine ⟨ts.map skipTag ++ ts.map (useTag c (p.a+0) (.base 0)) ++
       old.map (useTag (c*2^d) (p.a+d) (.delta (n+1))),?_,?_⟩
    · have dc : (2:Int)^p.a ∣ c := Int.dvd_mul_right _ _
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · rcases List.mem_append.mp hx with hx|hx
        · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
          obtain ⟨g,ge,ln,e,w⟩ := ht y hy
          exact ⟨g,ge,by simp [skipTag];omega,e,w⟩
        · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
          obtain ⟨g,ge,u⟩ := ht y hy
          exact ⟨g+0,ge,use_bound p n g 0 y u c dc _⟩
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        have b : ∃ g, HBound p n g y := by
          rcases List.mem_append.mp hy with hy|hy
          · exact ⟨0,table_bound p n y hy⟩
          · obtain ⟨g,_,b⟩ := ht _ hy
            exact ⟨g,b⟩
        obtain ⟨g,b⟩ := b
        exact ⟨g+d,Nat.le_add_left _ _, use_bound p n g d y b _ (dvd_mul dc (Int.dvd_refl _)) _⟩
    · intro f h
      unfold old c d
      rw [high_step h,eq _ (shift_ok h _),eq _ (shift_ok h _),eq _ (shift_ok h _),
        step_table h,eval_join,eval_join,eval_skipTag,eval_use h,eval_use h,eval_join]
      grind only

private theorem parity (m t : Nat) (b : m ≤ t) :
    elementary (2*m) t % 2 = if t=m then 1 else 0 := by
  induction m generalizing t with
  | zero =>
    cases t with
    | zero => rfl
    | succ t => simp [elementary,coeff]
  | succ m ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [show 2*(m+1)=2*m+1+1 by omega,elem_rec,elem_rec,
        Int.add_emod,Int.mul_emod ((↑(2*m+1:Nat):Int)+1),
        show ((↑(2*m+1:Nat):Int)+1)%2=0 by omega,Int.zero_mul,Int.zero_emod,
        Int.add_zero,Int.emod_emod,Int.add_emod,Int.mul_emod,
        show ((↑(2*m:Nat):Int)+1)%2=1 by omega,Int.one_mul,ih t (by omega),
        ih (t+1) (by omega)]
      split <;> split <;> simp_all <;> omega

private theorem max_gain (w : Int) (a : Nat) : ∃ g, (2:Int)^g ∣ w ∧
    ∀ i, i ≤ a → (2:Int)^i ∣ w → i ≤ g := by
  induction a with
  | zero => exact ⟨0, by simp,fun _ b _ => b⟩
  | succ a ih =>
    by_cases h : (2:Int)^(a+1) ∣ w
    · exact ⟨_,h,fun _ b _ => b⟩
    obtain ⟨g,d,b⟩ := ih
    refine ⟨g,d,fun i hi di => b _ ?_ di⟩
    have n : i≠a+1 := by intro e; exact h (e ▸ di)
    omega

private theorem reduce_pow {i j : Nat} {w : Int} (b : i≤j) (d : (2:Int)^j ∣ w) :
    (2:Int)^i ∣ w := by
  apply Int.dvd_trans _ d
  exact ⟨2^(j-i),by rw [←Int.pow_add,Nat.add_sub_of_le b]⟩

private def Benefit (p : Params) (t g : Nat) :=
  (t=p.L → 1 ≤ g) ∧
  (∀ v, Exact (t:Int) v → min (p.a-1) (p.a+p.b-1-v) ≤ g)

private theorem shape (p : Params) : (p.b=0 ∧ p.L=p.Q) ∨ (p.b=1 ∧ p.L=2*p.Q) := by
  have b := p.hb
  rcases show p.b=0 ∨ p.b=1 by omega with e|e
  · exact .inl ⟨e,by simp [Params.Q, Params.L,e]⟩
  · exact .inr ⟨e,by simp [Params.Q, Params.L,e,Nat.pow_succ,Nat.mul_comm]⟩

private theorem at_lead (p : Params) (m : Nat) (hm : p.lead m) :
    m ≤ p.L ∧ elementary p.L (p.L-m) % 2 = 1 := by
  rcases hm with rfl|rfl
  · rcases shape p with ⟨_,e⟩|⟨_,e⟩
    · simp [e,elem_zero]
    · rw [e,show 2*p.Q-p.Q=p.Q by omega,parity p.Q p.Q (by omega)]
      exact ⟨by omega,by simp⟩
  · simp [elem_zero]

private theorem benefit (p : Params) (t : Nat) : ∃ g,
    (2:Int)^g ∣ elementary p.L t ∧ Benefit p t g ∧
    (elementary p.L t%2=1 → g=0) := by
  obtain ⟨g,d,b⟩ := max_gain (elementary p.L t) (p.a-1)
  have a := p.ha
  refine ⟨g,d,⟨?_,?_⟩,?_⟩
  · intro eq
    subst t
    apply b 1 (by omega)
    let s := 2^(p.a+p.b-1)
    have pos : 0<s := Nat.pow_pos (by decide)
    have e : p.L=2*s := by
      unfold Params.L s
      rw [Nat.mul_comm,←Nat.pow_succ,show (p.a+p.b-1).succ=p.a+p.b by omega]
    rw [e,Int.pow_one,Int.dvd_iff_emod_eq_zero,parity s (2*s) (by omega),ite_eq_right (by omega)]
  · intro v hv
    apply b _ (by omega)
    exact reduce_pow (by omega) (elementary_gain (p.a+p.b) t v hv)
  · intro r
    by_cases h : 1≤g
    · have even := reduce_pow h d
      rw [Int.pow_one] at even
      omega
    omega

private def High (p : Params) (x : Term) := ∃ g, HBound p p.L g x ∧
  Benefit p x.xs.length g ∧ (p.lead x.m → g=0 ∨ p.a-1 ≤ g)

private def ErrHigh (p : Params) (x : Term) :=
  High p x ∧ (p.lead x.m → p.a*x.xs.length < x.e)

private def MainHigh (p : Params) (m : Nat) (x : Term) :=
  High p x ∧ x.m=m ∧ x.e=p.a*x.xs.length ∧ Exact x.w x.e ∧ Normal x.xs

private theorem main_high (p : Params) (m : Nat) (hm : p.lead m) :
    MainHigh p m (pureHigh p p.L (p.L-m)) := by
  obtain ⟨le,par⟩ := at_lead p m hm
  obtain ⟨g,d,b,u⟩ := benefit p (p.L-m)
  have e := u par
  subst g
  have hb := table_bound p p.L (pureHigh p p.L (p.L-m)) (List.mem_map.mpr
    ⟨p.L-m,List.mem_range.mpr (by omega),rfl⟩)
  refine ⟨⟨0,hb,by simpa [pureHigh], fun _ => .inl rfl⟩,by dsimp [pureHigh];omega,
    by simp [pureHigh],?_,?_⟩
  · exact ⟨elementary p.L (p.L-m)/2,congrArg ((2:Int)^(p.a*(p.L-m)) * ·)
      (show elementary p.L (p.L-m)=2*(elementary p.L (p.L-m)/2)+1 by omega)⟩
  · have z (n : Nat) : ((List.replicate n (.base 0)).map Tag.w).sum=0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ,List.map_cons,List.sum_cons,ih];rfl
    constructor
    · intro t ht
      exact ⟨0,(List.mem_replicate.mp ht).2⟩
    · rw [show (pureHigh p p.L (p.L-m)).xs=List.replicate (p.L-m) (.base 0) by rfl,z]
      exact Int.dvd_zero _

private theorem other_high (p : Params) (l : List Nat)
    (h : ∀ t ∈ l, t≤p.L ∧ ¬p.lead (p.L-t)) :
    ∃ ts, (∀ x ∈ ts, ErrHigh p x) ∧
      ∀ f, eval (l.map (pureHigh p p.L)) f = eval ts f := by
  induction l with
  | nil => exact ⟨[],by simp,fun _ => rfl⟩
  | cons t l ih =>
    obtain ⟨ts,ht,eq⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    obtain ⟨le,no⟩ := h _ (List.mem_cons_self)
    obtain ⟨g,d,b,_⟩ := benefit p t
    let x := { pureHigh p p.L t with e := p.a*t+g }
    refine ⟨x::ts,?_,fun f => ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · refine ⟨⟨g,?_,?_,fun u => (no u).elim⟩,fun u => (no u).elim⟩
        · simp only [x,pureHigh,HBound,List.length_replicate]
          exact ⟨by omega,trivial,dvd_mul (Int.dvd_refl _) d⟩
        · simpa [x,pureHigh] using b
      · exact ht _ hy
    · rw [List.map_cons,eval_cons,eval_cons,eq]
      rfl

private theorem sort_degrees (p : Params) :
    ∃ l, (List.range (p.L+1)).Perm
      ((p.L-p.Q) :: (if p.b=0 then l else (p.L-p.L)::l)) ∧
      ∀ t ∈ l, t≤p.L ∧ ¬p.lead (p.L-t) := by
  let r := List.range (p.L+1)
  let s := r.erase (p.L-p.Q)
  have perm : r.Perm ((p.L-p.Q)::s) := List.perm_cons_erase (List.mem_range.mpr (by omega))
  have sub (t : Nat) (h : t ∈ s) : t≤p.L ∧ p.L-t≠p.Q := by
    have ht := List.mem_range.mp (List.mem_of_mem_erase h)
    have e : t ≠ p.L-p.Q := by
      rintro rfl
      exact List.nodup_range.not_mem_erase h
    omega
  rcases shape p with ⟨b,q⟩|⟨b,q⟩
  · refine ⟨s,by simpa [b],?_⟩
    intro t ht
    obtain ⟨le,ne⟩ := sub _ ht
    exact ⟨le,by unfold Params.lead; omega⟩
  · have qp : 0 < p.Q := Nat.pow_pos (by decide)
    have h : p.L-p.L ∈ s :=
      (List.mem_erase_of_ne (by omega)).mpr (List.mem_range.mpr (by omega))
    refine ⟨s.erase (p.L-p.L),?_,?_⟩
    · rw [ite_eq_right (by omega)]
      exact perm.trans (.cons _ (List.perm_cons_erase h))
    · intro t ht
      obtain ⟨le,ne⟩ := sub _ (List.mem_of_mem_erase ht)
      have e : t ≠ p.L-p.L := by
        rintro rfl
        exact (List.nodup_range.erase _).not_mem_erase ht
      exact ⟨le,by unfold Params.lead; omega⟩

private theorem eval_perm (ts us : List Term) (h : ts.Perm us) (f : Func) :
    eval ts f = eval us f := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [eval_cons,eval_cons,ih]
  | swap x y l =>
    rw [eval_cons,eval_cons,eval_cons,eval_cons]
    omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem high_final (p : Params) :
    ∃ u v tail, MainHigh p p.Q u ∧ MainHigh p p.L v ∧ (∀ x ∈ tail, ErrHigh p x) ∧
      ∀ f, Multilin p f → f ((hi (p.a-1) p.L).map Vtx.raw) =
        eval (u::(if p.b=0 then tail else v::tail)) f := by
  obtain ⟨ts,ht,eq⟩ := high_sum p p.L
  obtain ⟨l,perm,h⟩ := sort_degrees p
  obtain ⟨us,hu,adj⟩ := other_high p l h
  refine ⟨_,_,us++ts,main_high p p.Q (.inl rfl),main_high p p.L (.inr rfl),?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hu _ hx
    · obtain ⟨g,ge,b⟩ := ht x hx
      have a := p.ha
      refine ⟨⟨g,b,⟨fun _ => by omega,fun v _ => by omega⟩,fun _ => .inr ge⟩,?_⟩
      have := b.2.1
      intro _
      omega
  · intro f hf
    rw [eq _ hf,table,eval_perm _ _ (perm.map _) f]
    split <;> simp only [List.map_cons,eval_cons,adj,eval_join,Int.add_assoc]

private def pair (x y : Term) : Term := ⟨x.w*y.w, x.m+y.m, x.xs++y.xs, x.e+y.e⟩

private theorem pair_fit {p : Params} {x y : Term}
    (len : x.m+x.xs.length+p.L=p.A) (ex : p.H ≤ x.e+(p.a-1)*x.m)
    (dx : (2:Int)^x.e ∣ x.w) (full : x.m=0 → x.e=p.H) (h : High p y) :
    WeightBound p (pair x y) ∧ (p.lead (pair x y).m →
      p.baseExp (pair x y).m+x.m ≤ (pair x y).e) := by
  have a := p.ha
  have L : p.Q≤p.L := (at_lead p p.Q (.inl rfl)).1
  have h0 : p.N-p.L ≤ p.H+p.a*p.L := by
    unfold Params.H
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hx : p.H+x.m ≤ x.e+p.a*x.m := by
    have m : (p.a-1)*x.m+x.m=p.a*x.m := by
      rw [←Nat.succ_mul,show (p.a-1).succ=p.a by omega]
    omega
  obtain ⟨g,⟨ly,ey,dy⟩,⟨last,b⟩,lead⟩ := h
  have m : p.a*y.m+p.a*y.xs.length=p.a*p.L := by rw [←Nat.mul_add,ly]
  have mb : p.a*(x.m+y.m)=p.a*x.m+p.a*y.m := Nat.mul_add _ _ _
  have key : p.H+p.a*p.L+x.m+g ≤ x.e+y.e+p.a*(x.m+y.m) := by omega
  simp only [pair,WeightBound,List.length_append]
  constructor
  · refine ⟨by omega,dvd_mul dx dy,x.m,g,by omega,by omega,by omega,
      fun e => last (by omega),?_,?_⟩
    · intro v hv le
      exact b v (by rwa [show y.xs.length=p.L-(x.m+y.m)+x.m by omega])
    · intro hp hm
      rw [hm,Nat.zero_add] at hp ⊢
      rcases lead hp with r|r
      · left
        rw [Params.baseExp,show p.L-y.m=y.xs.length by omega,full hm,ey,r,Nat.add_zero]
      exact .inr r
  · intro hp
    have le : x.m+y.m ≤ p.L := by unfold Params.lead at hp;omega
    have add : p.a*(p.L-(x.m+y.m))+p.a*(x.m+y.m)=p.a*p.L := by
      rw [←Nat.mul_add,Nat.sub_add_cancel le]
    unfold Params.baseExp
    omega

private theorem pair_main {p : Params} {x y : Term} {l : List Nat} {m : Nat}
    (len : l.length+p.L=p.A) (even : 2 ∣ sw l)
    (hx : UnitLow l p.H x) (hy : MainHigh p m y) : LeadingTerm p m (pair x y) := by
  obtain ⟨xm,xx,xe,xw⟩ := hx
  obtain ⟨h,ym,ye,yw,hb,hw⟩ := hy
  have fy : y.m+y.xs.length=p.L := by
    obtain ⟨_,b,_⟩ := h
    exact b.1
  refine ⟨(pair_fit (x:=x) (by simp [xm,xx,len]) (by omega) (xe.symm ▸ exact_dvd xw)
    (fun _ => xe) h).1, by simp [pair,xm,ym],?_,?_,?_⟩
  · simp only [pair,Params.baseExp,xe,ye,show p.L-m=y.xs.length by omega]
  · exact exact_mul (show Exact x.w x.e by rwa [xe]) yw
  · simp only [Normal,pair,List.map_append,List.sum_append,xx]
    constructor
    · intro z hz
      rcases List.mem_append.mp hz with hz|hz
      · obtain ⟨n,_,rfl⟩ := List.mem_map.mp hz
        exact ⟨n,rfl⟩
      exact hb _ hz
    · apply Int.dvd_add _ hw
      rw [List.map_map]
      exact even

private def plus (f : Func) (s : List Vtx) : Func := fun l => f (l++s)
private theorem plus_ok {p : Params} {f : Func} (h : Multilin p f) (s : List Vtx) :
    Multilin p (plus f s) :=
  ⟨fun _ _ r => h.1 _ _ (r.append_right _),fun i l => h.2.1 i (l++s),
    fun j l => h.2.2 j (l++s)⟩

private theorem eval_pair {p : Params} {f : Func} (h : Multilin p f) (x : Term)
    (ys : List Term) :
    eval (ys.map (pair x)) f = x.w * eval ys (plus f (vs x)) := by
  induction ys with
  | nil => simp [eval]
  | cons y ys ih =>
    have r : f (vs (pair x y)) = plus f (vs x) (vs y) := by
      apply h.1
      simp only [vs,pair,List.map_append,← List.replicate_append_replicate]
      apply List.Perm.trans _ List.perm_append_comm
      rw [List.append_assoc,List.append_assoc,← List.append_assoc (as:=List.replicate y.m _),
        ← List.append_assoc (as:=x.xs.map Vtx.E)]
      exact (List.perm_append_comm.append_right _).append_left _
    rw [List.map_cons,eval_cons,ih,eval_cons,Int.mul_add,r]
    exact congrArg (· + x.w*eval ys (plus f (vs x))) (Int.mul_assoc _ _ _)

private def pairs (xs ys : List Term) := xs.flatMap (fun x => ys.map (pair x))
private theorem eval_pairs {p : Params} {f : Func} (h : Multilin p f)
    (xs ys : List Term) (s : List Vtx) (hs : ∀ g, Multilin p g → g s = eval ys g) :
    eval (pairs xs ys) f = eval xs (plus f s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change eval (ys.map (pair x) ++ pairs xs ys) f = _
    have eq : plus f s (vs x) = eval ys (plus f (vs x)) :=
      (h.1 _ _ List.perm_append_comm).trans (hs _ (plus_ok h _))
    rw [eval_join,eval_pair h,ih,eval_cons,eq]

private theorem display_pairs {p : Params} {l : List Nat} {x u v : Term}
    {xs tail : List Term} (len : l.length+p.L=p.A) (even : 2 ∣ sw l)
    (hx : UnitLow l p.H x) (hs : ∀ z ∈ xs, OtherLow (p.a-1) l.length p.H z)
    (hu : MainHigh p p.Q u) (hv : MainHigh p p.L v) (ht : ∀ y ∈ tail, ErrHigh p y) :
    Expansion p (pairs (x::xs) (u::(if p.b=0 then tail else v::tail))) := by
  let ys := u::(if p.b=0 then tail else v::tail)
  refine ⟨pair x u,pair x v,tail.map (pair x) ++ pairs xs ys,
    pair_main len even hx hu,pair_main len even hx hv,?_,?_⟩
  · unfold ys pairs
    split <;> rfl
  intro z hz
  rcases List.mem_append.mp hz with hz|hz
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    obtain ⟨h,e⟩ := ht _ hy
    obtain ⟨xm,xx,xe,xw⟩ := hx
    refine ⟨(pair_fit (x:=x) (by simp [xm,xx,len]) (by omega) (xe.symm ▸ exact_dvd xw)
      (fun _ => xe) h).1,?_⟩
    simp only [pair,xm,Nat.zero_add,Params.baseExp,xe]
    intro lead
    obtain ⟨_,⟨ly,_⟩,_⟩ := h
    rw [show p.L-y.m=y.xs.length by omega]
    exact Nat.add_lt_add_left (e lead) _
  · obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    have high : High p y := by
      unfold ys at hy
      split at hy
      · rcases List.mem_cons.mp hy with rfl|hy
        · exact hu.1
        exact (ht _ hy).1
      · rcases List.mem_cons.mp hy with rfl|hy
        · exact hu.1
        rcases List.mem_cons.mp hy with rfl|hy
        · exact hv.1
        exact (ht _ hy).1
    obtain ⟨pos,la,ea,da⟩ := hs a ha
    obtain ⟨fit,gt⟩ := pair_fit (x:=a) (by omega) ea da (by omega) high
    exact ⟨fit,fun lead => by have := gt lead; omega⟩

private theorem expansion (p : Params) :
    ∃ ts, Expansion p ts ∧ ∀ f, Multilin p f →
      f (sides p) = (ts.map (fun x => x.w * f x.vs)).sum := by
  have a := p.ha
  have d : 2 ∣ p.L := by
    unfold Params.L
    exact ⟨2^(p.a+p.b-1),by
      rw [Nat.mul_comm,←Nat.pow_succ,show (p.a+p.b-1).succ=p.a+p.b by omega]⟩
  obtain ⟨l,e,perm,t,even,eq⟩ := classify (p.a-1) p.L d
  have ra : 2^(p.a-1)*p.L=p.A := by
    unfold Params.A Params.L Params.k
    rw [← Nat.pow_add,show p.a-1+(p.a+p.b)=2*p.a+p.b-1 by omega]
  have double : 2*p.A=p.N := by
    unfold Params.A Params.N Params.k
    rw [Nat.mul_comm,←Nat.pow_succ,show (2*p.a+p.b-1).succ=2*p.a+p.b by omega]
  rw [ra] at perm eq
  rw [double,show p.a-1+2=p.a+1 by omega] at eq
  have ee : e=p.H := by unfold Params.H;omega
  subst e
  have len : l.length+p.L=p.A := by
    simpa [hi,vals] using perm.length_eq.symm
  obtain ⟨x,xs,hx,hs,lo⟩ := low_sum p t
  obtain ⟨u,v,tail,hu,hv,ht,high⟩ := high_final p
  let ys := u::(if p.b=0 then tail else v::tail)
  refine ⟨pairs (x::xs) ys,display_pairs len even hx hs hu hv ht,?_⟩
  intro f h
  have ex : f (sides p) = plus (shift f .C) ((hi (p.a-1) p.L).map Vtx.raw)
      (l.map Vtx.raw) := by
    rw [sides,List.range_succ_eq_map,List.map_cons,h.2.1,Int.natCast_zero,
        Int.mul_zero,Int.zero_mul,Int.add_zero]
    apply h.1
    apply List.Perm.cons
    simpa only [List.map_append,vals] using perm.map Vtx.raw
  rw [ex,lo _ (plus_ok (shift_ok h _) _),←eval_pairs (shift_ok h .C) _ _ _ high]
  simp only [eval,vs,shift,Term.vs,List.replicate_succ,List.cons_append,ys]

end Side

/-- Collect all undifferenced high labels by degree independently of the functional.
Only the indicated one or two leading terms need separate treatment. -/
theorem side_expansion (p : Params) :
    ∃ ts, Expansion p ts ∧ ∀ f, Multilin p f →
      f (sides p) = (ts.map (fun x => x.w * f x.vs)).sum := Side.expansion p

/-! ## Binary arithmetic, factorials and row factors -/

private theorem num_half (n : Nat) : bits n = bits (n/2) + n%2 := by
  by_cases h : n=0
  · subst n; rfl
  · rw [bits,ite_eq_right h]

private theorem num_le (n : Nat) : bits n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n=0
    · rw [h,bits]; decide
    rw [num_half]
    have := ih (n/2) (by omega)
    omega

private theorem num_step (n : Nat) :
    ∃ v, Exact (n+1:Int) v ∧ bits n + 1 = bits (n+1) + v := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n%2=0
    · refine ⟨0,⟨(n:Int)/2,by rw [Int.pow_zero,Int.one_mul]; omega⟩,?_⟩
      rw [num_half n, num_half (n+1),show (n+1)/2=n/2 by omega]
      omega
    · obtain ⟨v,⟨z,hz⟩,hb⟩ := ih (n/2) (by omega)
      refine ⟨v+1,⟨z,?_⟩,?_⟩
      · rw [Int.pow_succ]
        have e : (n:Int)+1=2*((↑(n/2:Nat):Int)+1) := by omega
        rw [e,hz]
        ac_rfl
      · rw [num_half n, num_half (n+1),show (n+1)/2=n/2+1 by omega]
        omega

private theorem num_exists {t : Nat} (ht : 0 < t) : ∃ v, Exact (t:Int) v := by
  cases t with
  | zero => omega
  | succ n =>
    obtain ⟨v,h,_⟩ := num_step n
    exact ⟨v,by rw [Int.natCast_succ]; exact h⟩

private theorem num_add (m n : Nat) : bits (m+n) ≤ bits m + bits n := by
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    by_cases h : m=0
    · rw [h,Nat.zero_add]; omega
    have hi := ih (m/2) (by omega) (n/2)
    obtain ⟨v,_,hv⟩ := num_step (m/2+n/2)
    rw [num_half (m+n),num_half m,num_half n]
    by_cases hc : m%2+n%2=2
    · rw [show (m+n)/2=m/2+n/2+1 by omega]
      omega
    · rw [show (m+n)/2=m/2+n/2 by omega]
      omega

private theorem num_pow_add (h n : Nat) (hl : n < 2^h) :
    bits (2^h+n) = 1 + bits n := by
  induction h generalizing n with
  | zero =>
    rw [Nat.pow_zero] at hl
    rw [show n = 0 by omega, Nat.pow_zero, Nat.add_zero, num_half 1,show (1:Nat)/2=0 by decide]
    omega
  | succ h ih =>
    rw [Nat.pow_succ] at hl
    rw [num_half (2^(h+1)+n), num_half n, Nat.pow_succ,show (2^h*2+n)/2=2^h+n/2 by omega,
      ih (n/2) (by omega)]
    omega

private theorem num_mul {x y : Int} {a b : Nat} (h : Exact x a) (k : Exact y b) :
    Exact (x*y) (a+b) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := k
  exact ⟨2*m*n+m+n,by rw [hm,hn,Int.pow_add]; grind only⟩

theorem fac_exact (n : Nat) : Exact (facI n) (vf n) := by
  induction n with
  | zero => exact ⟨0, by simp [facI,vf]⟩
  | succ n ih =>
    obtain ⟨v,he,hb⟩ := num_step n
    have hv : vf (n+1)=v+vf n := by
      have := num_le n
      unfold vf
      omega
    rw [facI,hv]
    exact num_mul he ih

private theorem num_odd_cancel {x y : Int} (a : Nat) (hy : y%2 = 1)
    (h : Exact (x*y) a) : Exact x a := by
  induction a generalizing x with
  | zero =>
    obtain ⟨z,hz⟩ := h
    rw [Int.pow_zero,Int.one_mul] at hz
    have d := Int.mul_emod x y 2
    rw [hy, Int.mul_one] at d
    exact ⟨x/2,by rw [Int.pow_zero,Int.one_mul]; omega⟩
  | succ a ih =>
    obtain ⟨z,hz⟩ := h
    rw [Int.pow_succ,Int.mul_comm (2^a),Int.mul_assoc] at hz
    have d := Int.mul_emod x y 2
    rw [hy, Int.mul_one] at d
    have hx : x=2*(x/2) := by omega
    have e : Exact (x/2*y) a := by
      refine ⟨z,Int.eq_of_mul_eq_mul_left (show (2:Int)≠0 by decide) ?_⟩
      rw [← Int.mul_assoc, ← hx,hz]
    obtain ⟨w,hw⟩ := ih e
    refine ⟨w,?_⟩
    rw [hx,hw,Int.pow_succ]
    ac_rfl

private theorem num_cancel {x y : Int} {a b : Nat} (hy : Exact y b)
    (h : Exact (x*y) (a+b)) : Exact x a := by
  obtain ⟨z,hz⟩ := hy
  obtain ⟨w,hw⟩ := h
  apply num_odd_cancel (y:=2*z+1) a (by omega)
  refine ⟨w,Int.eq_of_mul_eq_mul_left (show (2:Int)^b ≠ 0 by exact Int.pow_ne_zero (by decide)) ?_⟩
  rw [hz,Int.pow_add] at hw
  calc
    _ = x * (2^b * (2*z+1)) := by ac_rfl
    _ = _ := by rw [hw]; ac_rfl

private theorem num_binom_partial (k n : Nat) (hn : n ≤ 2^k) :
    Exact ((((List.range (n+1)).map (fun i => (binom (2^k) i:Int))).prod) * facI n) (k*n) := by
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    simp [List.range_succ,binom,facI]
  | succ n ih =>
    have he := (bn (2^k) (n+1) hn).resolve_right (by omega)
    rw [Nat.add_sub_cancel] at he
    have hi := congrArg (fun x : Nat => (x:Int)) he
    simp only [Int.natCast_mul, Int.natCast_pow,Int.natCast_succ,show ((2:Nat):Int)=2 by rfl] at hi
    have h := binOdd k n hn
    have hc : Exact ((binom (2^k) (n+1):Int)*(n+1)) k :=
      ⟨(binom (2^k-1) n:Int)/2,by rw [← hi, show 2*((binom (2^k-1) n:Int)/2)+1=binom (2^k-1) n by omega]⟩
    have hw := num_mul (ih (by omega)) hc
    rw [List.range_succ, List.map_append, List.prod_append,facI,Nat.mul_succ]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Int.mul_one]
    obtain ⟨z,hz⟩ := hw
    refine ⟨z,?_⟩
    rw [← hz]
    ac_rfl

theorem binoms_exact (k : Nat) (hk : 1 ≤ k) :
    Exact (((List.range (2^k+1)).map (fun i => (binom (2^k) i:Int))).prod) ((k-1)*2^k+1) := by
  have h := num_binom_partial k (2^k) (Nat.le_refl _)
  have hp := Nat.pow_pos (n:=k) (by decide : 0<2)
  have hm := Nat.mul_le_mul_right (2^k) hk
  have hb := num_pow_add k 0 hp
  rw [Nat.add_zero, show bits 0 = 0 by rw [bits]; decide] at hb
  apply num_cancel (fac_exact (2^k))
  rw [show (k-1)*2^k+1+vf (2^k)=k*2^k by
    rw [Nat.sub_mul,Nat.one_mul,vf]
    omega]
  exact h

/-! ## Reference exponent at the surviving indices -/

private theorem num_Q (p : Params) : 4 ≤ p.Q := by
  exact Nat.pow_le_pow_right (by decide : 0 < 2) p.ha

private theorem num_L (p : Params) :
    (p.b=0 ∧ p.L=p.Q) ∨ (p.b=1 ∧ p.L=2*p.Q) := by
  have h := p.hb
  rcases (show p.b=0 ∨ p.b=1 by omega) with h|h
  · exact Or.inl ⟨h,by rw [Params.L,h,Nat.add_zero];rfl⟩
  · exact Or.inr ⟨h,by rw [Params.L,h,Nat.pow_succ'];rfl⟩

private theorem num_N (p : Params) : p.N = p.Q*p.L := by
  rw [Params.N,Params.Q,Params.L,← Nat.pow_add,Params.k]
  congr 1
  omega

private theorem num_range (p : Params) :
    (p.a+1)*p.L ≤ p.N ∧ 4*p.Q ≤ p.N ∧ p.L ≤ p.N := by
  have q := num_Q p
  have l : p.Q ≤ p.L := by rcases num_L p with h|h <;> omega
  have al : p.a+1 ≤ p.Q := Nat.lt_two_pow_self
  rw [num_N]
  refine ⟨Nat.mul_le_mul_right _ al, Nat.mul_le_mul (by omega) l, ?_⟩
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right p.L (show 1 ≤ p.Q by omega)

private theorem num_k (p : Params) : 4 ≤ p.k := by
  have := p.ha
  unfold Params.k
  omega

private theorem num_A (p : Params) : p.N = 2*p.A := by
  have := num_k p
  unfold Params.N Params.A
  rw [← Nat.pow_succ',show (p.k-1).succ=p.k by omega]

private theorem num_S (p : Params) :
    p.S + 2*p.L + p.Q =
    2*p.N + p.b*p.Q + (p.k-1) + 2*(p.A-1) := by
  have hn := (num_range p).2.1
  have ha := num_A p
  have hk := num_k p
  have hq := num_Q p
  unfold Params.S
  rcases num_L p with h|h <;> rw [h.1] <;> omega

private theorem num_k_mul (p : Params) (m : Nat) :
    (p.k-1)*(m+1) + m = 2*(p.a*m) + p.b*m + (p.k-1) := by
  rw [Nat.mul_succ]
  have h : (p.k-1)*m + m = p.k*m := by
    have := num_k p
    rw [← Nat.succ_mul, show (p.k-1).succ=p.k by omega]
  rw [Params.k,Nat.add_mul,Nat.mul_assoc] at h
  unfold Params.k
  omega

private theorem num_base (p : Params) (m : Nat) (hm : m ≤ p.L) :
    p.baseExp m + p.a*m = p.N - p.L := by
  have h := (num_range p).1
  have h1 := Nat.mul_le_mul_left p.a hm
  rw [Nat.succ_mul] at h
  rw [Params.baseExp,Params.H,Nat.succ_mul,Nat.mul_sub]
  omega

theorem end_exp (p : Params) (m : Nat) (hm : p.lead m) :
    p.S = 2*p.baseExp m + (p.k-1)*(m+1) + 2*(p.A-1) := by
  have hn := (num_range p).2.2
  have h0 := num_S p
  have h1 := num_k_mul p m
  have h2 := num_base p m (by
    unfold Params.lead at hm
    rcases num_L p with h|h <;> omega)
  unfold Params.lead at hm
  rcases num_L p with h|h <;> rw [h.1] at h0 h1 <;> omega

theorem shift_exp (p : Params) :
    (p.k-1)*(p.N+1) + oddExponent p.k = ((p.k-1)*p.N+1) + p.T := by
  have ha := p.ha
  have hb := p.hb
  have hn := (num_range p).2.1
  have hq := num_Q p
  have h1 : p.k%2=p.b := by unfold Params.k; omega
  have h2 : p.k/2=p.a := by unfold Params.k; omega
  rw [Nat.mul_succ,oddExponent,h1,h2,Params.T,Params.S]
  have hk := num_k p
  unfold Params.N Params.Q at *
  rcases (show p.b=0 ∨ p.b=1 by omega) with h|h <;> rw [h] <;> split <;> omega

/-! ## Separation of all other terms in the grouped expansion -/

private def numCost (p : Params) (x : Term) (q D : Nat) : Prop :=
  p.N - p.L + D ≤ x.e + p.a*q

private theorem num_fit (p : Params) (x : Term) (q i : Nat)
    (hx : AdmissibleTerm p x) (u : x.m+i=q) :
    ∃ r g, r ≤ x.m ∧ q ≤ p.L+(i+r) ∧ numCost p x q (p.a*i+r+g) ∧
      (x.m=0 → 1 ≤ g) ∧
      (∀ v, Exact ((p.L-x.m+r:Nat):Int) v → x.m ≤ p.L →
        min (p.a-1) (p.a+p.b-1-v) ≤ g) := by
  obtain ⟨r,g,hr,hq,he,hz,hv,_⟩ := hx.1.2.2
  refine ⟨r,g,hr,by omega,?_,hz,hv⟩
  unfold numCost
  rw [← u,Nat.mul_add]
  omega

private theorem num_side (p : Params) (x : Term) (q i : Nat)
    (hx : AdmissibleTerm p x) (u : x.m+i=q) (hq : q < p.L) :
    ∃ d z, d ≤ q ∧ Exact ((p.L-q+d:Nat):Int) z ∧
      numCost p x q (d+min (p.a-1) (p.a+p.b-1-z)) := by
  obtain ⟨r,g,hr,_,he,_,hv⟩ := num_fit p x q i hx u
  obtain ⟨z,hz⟩ := num_exists (show 0 < p.L-q+(i+r) by omega)
  refine ⟨i+r,z,by omega,hz,?_⟩
  rw [show p.L-q+(i+r)=p.L-x.m+r by omega] at hz
  have hg := hv z hz (by omega)
  have hi : i ≤ p.a*i := by
    have := p.ha
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right i (show 1 ≤ p.a by omega)
  unfold numCost at *
  omega

private theorem num_tail (p : Params) (x : Term) (q i : Nat)
    (hx : AdmissibleTerm p x) (u : x.m+i=q) :
    numCost p x q (q-p.L) := by
  obtain ⟨r,g,hr,hq,he,_⟩ := num_fit p x q i hx u
  have hi : i ≤ p.a*i := by
    have := p.ha
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right i (show 1 ≤ p.a by omega)
  unfold numCost at *
  omega

private theorem num_end (p : Params) (x : Term) (q i : Nat)
    (hx : AdmissibleTerm p x) (u : x.m+i=q) (hq : p.lead q) :
    ∃ D, numCost p x q D ∧ (0 < i → 2 ≤ D) ∧ (¬Normal x.xs → 1 ≤ D) := by
  by_cases h : i=0
  · subst i
    rw [Nat.add_zero] at u
    have hl : q ≤ p.L := by
      unfold Params.lead at hq
      rcases num_L p with h|h <;> omega
    have hb := num_base p q hl
    rcases hx.2 (u.symm ▸ hq) with hn|hn
    · rw [u] at hn
      refine ⟨1,?_,by omega,by omega⟩
      unfold numCost
      omega
    · refine ⟨0,?_,by omega,fun hn' => False.elim (hn' hn)⟩
      have := num_tail p x q 0 hx (by omega)
      unfold numCost at *
      omega
  · obtain ⟨r,g,hr,_,he,_⟩ := num_fit p x q i hx u
    have hi : 2*1 ≤ p.a*i := Nat.mul_le_mul p.ha (by omega)
    refine ⟨2,?_,by omega,by omega⟩
    unfold numCost at *
    omega

private theorem num_bits_endpoint (p : Params) (q : Nat) (hq : p.lead q) (j : Nat)
    (hj : j < 4) : bits (q+j)=1+bits j := by
  have h := num_Q p
  rcases hq with rfl|rfl
  · exact num_pow_add p.a j (Nat.lt_of_lt_of_le hj h)
  · have hl : 4 ≤ p.L := by rcases num_L p with h|h <;> omega
    exact num_pow_add (p.a+p.b) j (Nat.lt_of_lt_of_le hj hl)

private theorem num_bits_pos {n : Nat} (hn : 0 < n) : 1 ≤ bits n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [num_half]
    by_cases h : n/2=0
    · omega
    · have := ih (n/2) (by omega) (by omega); omega

private theorem num_end_gap (p : Params) (x y : Term) (q i j l : Nat)
    (hx : AdmissibleTerm p x) (hy : AdmissibleTerm p y) (u : x.m+i=q) (v : y.m+j=q)
    (hq : p.lead q) (away : ¬(p.lead q ∧ i=0 ∧ j=0 ∧ l=0)) :
    ∃ D D', numCost p x q D ∧ numCost p y q D' ∧
      bits (q+1) + p.b + q + p.b*p.Q ≤
        bits (q+l) + D + D' + l/2 +
          (if l=1 ∧ Normal x.xs ∧ Normal y.xs then 1 else 0) + p.Q + p.b*q := by
  obtain ⟨D,hd,hi,h1⟩ := num_end p x q i hx u hq
  obtain ⟨D',hd',hj,h2⟩ := num_end p y q j hy v hq
  refine ⟨D,D',hd,hd',?_⟩
  have he : q+p.b*p.Q=p.Q+p.b*q := by
    unfold Params.lead at hq
    rcases num_L p with h|h <;> rw [h.1] <;> omega
  have hb := p.hb
  have hq1 := num_bits_endpoint p q hq 1 (by decide)
  rw [show bits 1=1 by rw [bits,bits];decide] at hq1
  have hq0 : 0 < q := by
    have h := num_Q p
    unfold Params.lead at hq
    rcases num_L p with h|h <;> omega
  have hp := num_bits_pos (show 0 < q+l by omega)
  by_cases h : l=0
  · have hg : 2 ≤ D + D' := by
      by_cases hh : 0 < i
      · have := hi hh;omega
      have := hj (by
        by_cases hh' : j=0
        · exact False.elim (away ⟨hq,by omega,hh',h⟩)
        omega)
      omega
    omega
  by_cases hl : l < 4
  · have h3 := num_bits_endpoint p q hq l hl
    have h4 := num_bits_pos (show 0 < l by omega)
    by_cases l1 : l=1
    · by_cases hx' : Normal x.xs
      · by_cases hy' : Normal y.xs
        · rw [ite_eq_left ⟨l1,hx',hy'⟩];omega
        · have := h2 hy';omega
      · have := h1 hx';omega
    omega
  omega

private theorem num_gap (p : Params) (x y : Term) (q i j l : Nat)
    (hx : AdmissibleTerm p x) (hy : AdmissibleTerm p y) (u : x.m+i=q) (v : y.m+j=q)
    (away : ¬(p.lead q ∧ i=0 ∧ j=0 ∧ l=0)) :
    ∃ D D', numCost p x q D ∧ numCost p y q D' ∧
      bits (q+1) + p.b + q + p.b*p.Q ≤
        bits (q+l) + D + D' + l/2 +
          (if l=1 ∧ Normal x.xs ∧ Normal y.xs then 1 else 0) + p.Q + p.b*q := by
  by_cases h : p.lead q
  · exact num_end_gap p x y q i j l hx hy u v h away
  by_cases hz : q=0
  · subst hz
    obtain ⟨r,g,_,_,he,ht,_⟩ := num_fit p x 0 i hx u
    obtain ⟨r',g',_,_,he',ht',_⟩ := num_fit p y 0 j hy v
    have f := ht (by omega)
    have f' := ht' (by omega)
    have hb := p.hb
    have hq : p.b*p.Q ≤ p.Q := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right p.Q hb
    refine ⟨_,_,he,he',?_⟩
    rw [show bits (0+1)=1 by rw [bits,bits];decide]
    omega
  have ht := num_tail p x q i hx u
  have ht' := num_tail p y q j hy v
  by_cases hq : p.L < q
  · refine ⟨_,_,ht,ht',?_⟩
    have hs := separate_large (p.a+p.b) q l hq
    change bits (q+1) + 1 ≤ (q-p.L) + 1 + bits (q+l) ∧
      bits (q+1) + 2 ≤ 2*(q-p.L) + 1 + bits (q+l) at hs
    rcases num_L p with hl|hl <;> rw [hl.1] <;> omega
  have hneq : q ≠ p.Q := fun e => h (Or.inl e)
  have hneq' : q ≠ p.L := fun e => h (Or.inr e)
  have hl : q < p.L := by omega
  obtain ⟨d,z,hd,hz0,t⟩ := num_side p x q i hx u hl
  have ha := p.ha
  rcases num_L p with he|he
  · refine ⟨_,_,t,ht',?_⟩
    rw [he.1,Nat.add_zero]
    rw [he.2] at hz0
    have hs := separate_even_low p.a q d z (by omega) (by
      change q < p.Q;omega) hz0
    have hp := num_bits_pos (show 0 < q+l by omega)
    change bits (q+1) ≤ (p.Q-q) + d + (p.a-1-z) at hs
    omega
  · obtain ⟨d',z',hd',hz0',t'⟩ := num_side p y q j hy v hl
    refine ⟨_,_,t,t',?_⟩
    have hL : p.L = 2^(p.a+1) := by rw [Params.L,he.1]
    rw [hL] at hz0 hz0' hl
    have hs := separate_odd_interior p.a q l d z d' z' ha (by omega) hl hneq hd hd' hz0 hz0'
    unfold penalty at hs
    rw [he.1]
    omega

/-- Every nonleading block clears the target after division by the slot
factorials. At a single even-even match either normality gives the extra
factor, or one of the two sides already carries the extra factor. -/
theorem sep (p : Params) (x y : Term) (q i j s l : Nat)
    (hx : AdmissibleTerm p x) (hy : AdmissibleTerm p y)
    (u : x.m+i=q) (v : y.m+j=q) (w : i+j+s=q+l)
    (away : ¬(p.lead q ∧ i=0 ∧ j=0 ∧ l=0)) :
    p.T+1 + vf i + vf j + vf s ≤
      x.e + y.e + (p.k-1)*(q+1) + vf (q+1) + l + l/2 + 2*(p.A-1) +
        (if l=1 ∧ Normal x.xs ∧ Normal y.xs then 1 else 0) := by
  obtain ⟨D,D',he,he',hs⟩ := num_gap p x y q i j l hx hy u v away
  unfold numCost at he he'
  have hb := num_add (i+j) s
  rw [w] at hb
  have hc := num_add i j
  have hi := num_le i
  have hj := num_le j
  have ht := num_le s
  have hn := (num_range p).2.2
  have h0 := num_S p
  have h1 := num_k_mul p q
  unfold Params.T vf
  omega

end Krawtchouk.Odd.Family

namespace Krawtchouk.Odd.Family
open Krawtchouk.More
open scoped Classical
set_option maxHeartbeats 3000000

/-! ## Finite sums, ordered selections and complementary sublists -/
section
variable {α β γ : Type}

def tot (l : List α) (f : α → Int) := (l.map f).sum

@[simp] theorem tn (f : α → Int) : tot [] f = 0 := rfl
@[simp] theorem tc (x : α) (l : List α) (f : α → Int) :
    tot (x::l) f = f x + tot l f := rfl
theorem tm (l : List α) (f : α → β) (g : β → Int) :
    tot (l.map f) g = tot l (fun x => g (f x)) := by simp [tot,Function.comp_def]
theorem ta (l r : List α) (f : α → Int) :
    tot (l++r) f = tot l f + tot r f := by simp [tot,List.sum_append]
theorem te {l : List α} {f g : α → Int} (e : ∀ x ∈ l, f x = g x) :
    tot l f = tot l g := congrArg List.sum (List.map_congr_left e)
theorem tz {l : List α} {f : α → Int} (e : ∀ x ∈ l, f x = 0) :
    tot l f = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [tc,e _ (by simp),ih (by intro y h;exact e y (by simp [h])),Int.zero_add]
theorem td {l : List α} {f : α → Int} {d : Int} (e : ∀ x ∈ l, d ∣ f x) :
    d ∣ tot l f := by
  induction l with
  | nil => exact Int.dvd_zero _
  | cons x l ih => exact Int.dvd_add (e _ (by simp)) (ih (by intro y h;exact e y (by simp [h])))
theorem tadd (l : List α) (f g : α → Int) :
    tot l (fun i => f i + g i) = tot l f + tot l g := sum_map_add_int _ _ _
theorem tl (l : List α) (k : Int) (f : α → Int) :
    tot l (fun i => k * f i) = k * tot l f := sum_map_mul_left_int _ _ _
theorem tr (l : List α) (k : Int) (f : α → Int) :
    tot l (fun i => f i * k) = tot l f * k := by
  simp only [Int.mul_comm _ k,tl]
theorem tswap (l : List α) (r : List β) (f : α → β → Int) :
    tot l (fun i => tot r (f i)) = tot r (fun j => tot l (fun i => f i j)) := by
  induction l with
  | nil => simp only [tn]; symm; apply tz; simp
  | cons x l ih => simp only [tc,ih,tadd]
theorem tconst (l : List α) (k : Int) : tot l (fun _ => k) = (l.length:Int)*k := by
  induction l with
  | nil => simp
  | cons x l ih => rw [tc,ih,List.length_cons,Int.natCast_succ];grind only

def pick : List α → List (α × List α)
| [] => []
| x::l => (x,l)::(pick l).map (fun p => (p.1,x::p.2))

theorem pickProp {x : α} {l t : List α} (h : (x,t) ∈ pick l) :
    l.Perm (x::t) := by
  induction l generalizing t with
  | nil => simp [pick] at h
  | cons y l ih =>
    simp only [pick,List.mem_cons,List.mem_map,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨⟨z,w⟩,hw,rfl,rfl⟩
    · exact .refl _
    · exact ((ih hw).cons _).trans (.swap _ _ _)

theorem pickLen (l : List α) : (pick l).length=l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [pick,ih]

def cuts : List α → List (List α × List α)
| [] => [([],[])]
| x::l => (cuts l).map (fun p => (x::p.1,p.2)) ++ (cuts l).map (fun p => (p.1,x::p.2))

theorem cutProp {l : List α} {p} (h : p ∈ cuts l) : l.Perm (p.1++p.2) := by
  induction l generalizing p with
  | nil => simp [cuts] at h; subst p; exact .refl _
  | cons x l ih =>
    simp only [cuts,List.mem_append,List.mem_map] at h
    rcases h with ⟨z,hz,rfl⟩|⟨z,hz,rfl⟩
    · exact (ih hz).cons _
    · exact ((ih hz).cons _).trans List.perm_middle.symm

theorem cutLen {l : List α} {p} (h : p ∈ cuts l) : p.1.length+p.2.length=l.length := by
  rw [←List.length_append]; exact (cutProp h).length_eq.symm

theorem pickCut (l : List α) (f : α → List α → List α → Int) :
    tot (cuts l) (fun c => tot (pick c.1) fun p => f p.1 p.2 c.2) =
    tot (pick l) (fun p => tot (cuts p.2) fun c => f p.1 c.1 c.2) := by
  induction l generalizing f with
  | nil => simp [cuts,pick]
  | cons x l ih =>
    simp only [cuts,pick,ta,tm,tc,tadd]
    rw [ih (fun z a b => f z (x::a) b), ih (fun z a b => f z a (x::b)),Int.add_assoc]

def Pe (M : α → β → Int) : List α → List β → Int
| [], v => if v=[] then 1 else 0
| x::l, v => tot (pick v) fun p => M x p.1 * Pe M l p.2

theorem pe_deg (M : α → β → Int) (l : List α) (v : List β) (ne : l.length ≠ v.length) :
    Pe M l v = 0 := by
  induction l generalizing v with
  | nil => cases v <;> simp_all [Pe]
  | cons x l ih =>
    rw [Pe]; apply tz; rintro ⟨i,t⟩ h
    have := (pickProp h).length_eq
    simp only [List.length_cons] at ne this
    rw [ih _ (by exact show l.length ≠ t.length by omega), Int.mul_zero]

theorem pe_both (M : α → β → Int) (x : α) (y : β) (r : List α) (c : List β) :
    Pe M (x::r) (y::c) =
      M x y * Pe M r c + tot (pick c) (fun v => M x v.1 * Pe M r (y::v.2)) := by
  rw [Pe,pick,tc,tm]

theorem pe_flip (M : α → β → Int) (l : List α) (v : List β) :
    Pe M l v = Pe (fun i j => M j i) v l := by
  suffices aux : ∀ n : Nat, ∀ (l : List α) (v : List β), l.length+v.length=n →
      Pe M l v = Pe (fun i j => M j i) v l by exact aux _ _ _ rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l v hn
    cases l with
    | nil => cases v <;> simp [Pe,pick]
    | cons x r =>
      cases v with
      | nil => simp [Pe,pick]
      | cons y c =>
        simp only [List.length_cons] at hn
        rw [pe_both, pe_both (fun i j => M j i), ih _ (by exact show r.length+c.length<n by omega) r c rfl]
        congr 1
        let f := fun (i : α × List α) (j : β × List β) =>
          M x j.1 * (M i.1 y * Pe M i.2 j.2)
        apply Eq.trans (b:=tot (pick c) (fun j => tot (pick r) fun i => f i j))
        · apply te; rintro ⟨j,t⟩ h
          have := (pickProp h).length_eq
          simp only [List.length_cons] at this
          rw [ih (r.length+(y::t).length) (by simp;omega) r (y::t) rfl,Pe,←tl]
          apply te; intro i hi
          have eq := (pickProp (x:=i.1) (t:=i.2) hi).length_eq
          simp only [List.length_cons] at eq
          simp only [f]
          rw [ih (i.2.length+t.length) (by omega) i.2 t rfl]
        · rw [← tswap]
          apply te; rintro ⟨i,t⟩ h
          have := (pickProp h).length_eq
          simp only [List.length_cons] at this
          rw [← ih ((x::t).length+c.length) (by simp;omega) (x::t) c rfl,Pe,←tl]
          apply te; intro j _
          unfold f; grind only

theorem cutZero (l : List α) (f : List α → List α → Int)
    (h : ∀ x r s, f (x::r) s = 0) :
    tot (cuts l) (fun c => f c.1 c.2) = f [] l := by
  induction l generalizing f with
  | nil => simp [cuts]
  | cons x l ih =>
    rw [cuts,ta,tm,tm,tz (f:=fun p : List α × List α => f (x::p.1) p.2) (by intros;apply h),
      Int.zero_add,ih (fun a b => f a (x::b)) (by intros;apply h)]

theorem pe_app (M : α → β → Int) (u v : List α) (l : List β) :
    Pe M (u++v) l = tot (cuts l) (fun c => Pe M u c.1 * Pe M v c.2) := by
  induction u generalizing l with
  | nil =>
    rw [List.nil_append,cutZero l (fun a b => Pe M [] a * Pe M v b) (by simp [Pe])]
    simp [Pe]
  | cons x u ih =>
    rw [List.cons_append,Pe]
    simp only [Pe.eq_2,ih,←tl,←tr]
    rw [pickCut l (fun y a b => M x y * Pe M u a * Pe M v b)]
    apply te;intros
    apply te;intros;grind only

theorem pe_capp (M : α → β → Int) (r : List α) (u v : List β) :
    Pe M r (u++v) = tot (cuts r) (fun c => Pe M c.1 u * Pe M c.2 v) := by
  rw [pe_flip,pe_app];apply te;intro c _;rw [pe_flip M,pe_flip M]

theorem pe_perm (M : α → β → Int) {u v : List α} (h : u.Perm v) (l : List β) :
    Pe M u l = Pe M v l := by
  induction h generalizing l with
  | nil => rfl
  | cons x _ ih => rw [Pe,Pe];apply te;intros; rw [ih]
  | swap x y r =>
    have pair (l : List β) : Pe M [x,y] l = Pe M [y,x] l := by
      by_cases e : l.length=2
      · match l with
        | a::b::[] => simp [Pe,pick];grind only
        | [] | [_] | _::_::_::_ => simp at e
      · rw [pe_deg _ [x,y] _ (by simp;omega),pe_deg _ [y,x] _ (by simp;omega)]
    change Pe M ([y,x]++r) l = Pe M ([x,y]++r) l
    rw [pe_app,pe_app];apply te;intros; rw [pair]
  | trans _ _ h1 h2 => exact (h1 _).trans (h2 _)

theorem pe_cp (M : α → β → Int) (l : List α) {u v : List β} (h : u.Perm v) :
    Pe M l u = Pe M l v := by rw [pe_flip,pe_flip M,pe_perm _ h]

theorem pe_map (M : α → β → Int) (f : γ → α) (l : List γ) (v : List β) :
    Pe M (l.map f) v = Pe (fun i j => M (f i) j) l v := by
  induction l generalizing v with
  | nil => rfl
  | cons x l ih => rw [List.map_cons,Pe,Pe]; apply te; intros; rw [ih]

theorem pe_cm (M : α → β → Int) (f : γ → β) (l : List α) (v : List γ) :
    Pe M l (v.map f) = Pe (fun i j => M i (f j)) l v := by rw [pe_flip,pe_map,pe_flip]

theorem pe_eq {M R : α → β → Int} {u : List α} {v : List β}
    (he : ∀ i ∈ u, ∀ j ∈ v, M i j = R i j) : Pe M u v = Pe R u v := by
  induction u generalizing v with
  | nil => rfl
  | cons x u ih =>
    rw [Pe,Pe];apply te;rintro ⟨y,t⟩ h
    have hy := pickProp h
    have hv (a) (ha : a ∈ y::t) := hy.mem_iff.mpr ha
    simp only
    rw [he x (by simp) y (hv _ (by simp)), ih (by
      intro i hi j hj; exact he i (by simp [hi]) j (hv _ (by simp [hj])))]

theorem pe_zero {M : α → β → Int} {u : List α} {v : List β} {x : α} (hx : x ∈ u)
    (h : ∀ j ∈ v, M x j = 0) : Pe M u v = 0 := by
  obtain ⟨b,c,e⟩ := List.append_of_mem hx
  rw [e,pe_perm _ List.perm_middle,Pe]
  apply tz; rintro ⟨j,t⟩ ht
  rw [h j ((pickProp ht).mem_iff.mpr (by simp)), Int.zero_mul]

theorem pe_czero {M : α → β → Int} {u : List α} {v : List β} {y : β} (hy : y ∈ v)
    (h : ∀ i ∈ u, M i y = 0) : Pe M u v = 0 := by rw [pe_flip];exact pe_zero hy h

theorem pe_linear {M : α → β → Int} {x y z : α} (w : Int)
    (e : ∀ j, M x j=M y j + w*M z j) (l : List α) (v : List β) :
    Pe M (x::l) v = Pe M (y::l) v + w*Pe M (z::l) v := by
  simp only [Pe.eq_2,e,Int.add_mul,Int.mul_assoc,tadd,tl]

theorem pe_dist (M : α → β → Int) (x y z : γ → α) (h : ∀ i j, M (x i) j=M (y i) j+M (z i) j)
    (l : List γ) (u : List α) (v : List β) :
    Pe M (l.map x ++ u) v = tot (cuts l) (fun p => Pe M (p.1.map y ++ (p.2.map z ++ u)) v) := by
  induction l generalizing u with
  | nil => simp [cuts]
  | cons i l ih =>
    rw [List.map_cons,List.cons_append,pe_linear 1
        (show ∀ j, M (x i) j=M (y i) j+1*M (z i) j by simp [h]),Int.one_mul]
    rw [pe_perm _ List.perm_middle.symm,pe_perm M (List.perm_middle (a:=z i)).symm,ih,ih,cuts,ta,tm,tm]
    congr 1
    · apply te;intro p _
      simp only [List.map_cons,List.cons_append,← List.append_assoc]
      exact pe_perm M List.perm_middle v
    · apply te; intro p _
      simp only [List.map_cons,List.cons_append]
      exact pe_perm M (List.perm_middle.append_left _) v

theorem pe_add (A B : α → β → Int) (u : List α) (v : List β) :
    Pe (fun i j => A i j+B i j) u v =
      tot (cuts u) (fun p => tot (cuts v) fun q => Pe A p.1 q.1 * Pe B p.2 q.2) := by
  let R : (Nat × α) → β → Int := fun z j =>
    if z.1=0 then A z.2 j+B z.2 j else if z.1=1 then A z.2 j else B z.2 j
  let f := fun (n : Nat) (i : α) => (n,i)
  have e := pe_dist R (f 0) (f 1) (f 2) (by intros; rfl) u [] v
  simp only [List.append_nil,pe_map] at e
  apply e.trans
  apply te; intro p _
  rw [pe_app]
  simp only [pe_map]
  rfl

theorem cutFix (l m n : List α) (f : List α → List α → Int)
    (hl : ∀ i ∈ l, ∀ u v, i ∈ v → f u v=0)
    (hm : ∀ i ∈ m, ∀ u v, i ∈ u → f u v=0) :
    tot (cuts (l++m++n)) (fun p => f p.1 p.2) =
      tot (cuts n) (fun p => f (l++p.1) (m++p.2)) := by
  induction l generalizing f with
  | cons i l ih =>
    simp only [List.cons_append,cuts,ta,tm]
    rw [tz (f:=fun p : List α × List α => f p.1 (i::p.2)) (by
      intros; exact hl i (by simp) _ _ (by simp)), Int.add_zero]
    exact ih (fun u v => f (i::u) v) (by intro j hj u v h; exact hl j (by simp [hj]) _ _ h)
      (by intro j hj u v h; exact hm j hj _ _ (by simp [h]))
  | nil =>
    simp only [List.nil_append]
    clear hl
    induction m generalizing f with
    | nil => simp
    | cons i m ih =>
      simp only [List.cons_append,cuts,ta,tm]
      rw [tz (f:=fun p : List α × List α => f (i::p.1) p.2) (by
        intros;exact hm i (by simp) _ _ (by simp)),Int.zero_add]
      exact ih (fun u v => f u (i::v)) (by intro j hj u v h;exact hm j (by simp [hj]) _ _ h)

theorem pe_split (A B : α → β → Int) (x y u : List α) (z t v : List β)
    (hx : ∀ i ∈ x, ∀ j, B i j=0) (hy : ∀ i ∈ y, ∀ j, A i j=0)
    (hz : ∀ j ∈ z, ∀ i, B i j=0) (ht : ∀ j ∈ t, ∀ i, A i j=0) :
    Pe (fun i j => A i j+B i j) (x++y++u) (z++t++v) =
    tot (cuts u) (fun p => tot (cuts v) fun q =>
      Pe A (x++p.1) (z++q.1) * Pe B (y++p.2) (t++q.2)) := by
  rw [pe_add,cutFix x y u (fun a b => tot (cuts (z++t++v)) fun q => Pe A a q.1 * Pe B b q.2)]
  · apply te; intro p _
    apply cutFix z t v (fun a b => Pe A (x++p.1) a * Pe B (y++p.2) b)
    · intro j hj a b h; rw [pe_czero h (fun i _ => hz j hj i),Int.mul_zero]
    · intro j hj a b h; rw [pe_czero h (fun i _ => ht j hj i),Int.zero_mul]
  · intro i hi a b h; apply tz; intros;rw [pe_zero h (fun j _ => hx i hi j),Int.mul_zero]
  · intro i hi a b h; apply tz; intros;rw [pe_zero h (fun j _ => hy i hi j),Int.zero_mul]

def selectN (l : List α) (n : Nat) := (cuts l).filter fun c => c.1.length == n

theorem sel_prop {l : List α} {n : Nat} {p} (h : p ∈ selectN l n) :
    p ∈ cuts l ∧ p.1.length=n := by simpa only [selectN,List.mem_filter,beq_iff_eq] using h
end

def pv (fs : List Vec) (u : List Nat) := Pe (fun f i => f i) fs u

/-- Couple s pairs of odd labels. Each pair gets one common color.
The two lists carry the factors already assigned on the two sides. -/
def bridge (cs : List Color) (u v : List Nat) : Nat → List Vec → List Vec → Int
| 0, fs, gs => pv fs u * pv gs v
| s+1, fs, gs => tot cs fun c => bridge cs u v s (c.1::fs) (c.2::gs)

def Kernel.colors {k a : Nat} (B : Kernel k a) : List Color :=
  (fun u => -B.D*oz u,oz)::B.cs

def os (p : Params) := List.range p.A
def slots (i : Nat) (fs : List Vec) := List.replicate i (fun _ : Nat => (1:Int)) ++ fs

def productP (p : Params) (B : Kernel p.k p.a) (i j s : Nat) (X Y : List Tag) :=
  bridge B.colors (os p) (os p) s (slots i (Y.map B.F)) (slots j (X.map B.F))

def mid (p : Params) (B : Kernel p.k p.a) (i j s l : Nat) (X Y : List Tag) :=
  tot (selectN X l) fun x => tot (selectN Y l) fun y =>
    Pe B.W x.1 y.1 * productP p B i j s x.2 y.2

def diagP (p : Params) (B : Kernel p.k p.a) (q : Nat) (X : List Tag) :=
  pv (List.replicate q oz ++ X.map B.F) (os p)

end Krawtchouk.Odd.Family

namespace Krawtchouk.Odd.Family
open Krawtchouk.More
open scoped Classical
set_option maxHeartbeats 3000000

def clean {k a} (B : Kernel k a) : Vtx → Vtx → Int
| .E x, .E y => 2*B.W x y
| .E x, .O v => B.F x v
| .O u, .E y => B.F y u
| .O u, .O v => B.c + dot B.colors u v
| .C, .C | .C, .O _ | .O _, .C => B.c
| _, _ => 0

def lab (p : Params) := (os p).map Vtx.O

def weightedPermanent (p : Params) (B : Kernel p.k p.a) (x y : Term) :=
  x.w * y.w * Pe (clean B) (x.vs ++ lab p) (y.vs ++ lab p)

noncomputable def mainContribution (p : Params) (B : Kernel p.k p.a) (x y : Term) :=
  if x.m=y.m ∧ p.lead x.m then
    x.w*y.w * (((x.m:Int)+1)*B.c^(x.m+1)) *
      ((-B.D)^x.m * diagP p B x.m x.xs * diagP p B x.m y.xs)
  else 0

end Krawtchouk.Odd.Family

namespace Krawtchouk.Odd.Family
open Krawtchouk.More
open scoped Classical
set_option maxHeartbeats 3000000

/-! ## Labeled slots in the odd-odd block -/
section
variable {α β : Type}

theorem pick_def {α : Type} (x : α × List α) {l : List α} (h : x ∈ pick l) :
    l.Perm (x.1::x.2) := pickProp h

theorem picked {α : Type} {x : α × List α} {l : List α} (h : x ∈ pick l) :
    x.2.length+1=l.length := (pick_def x h).length_eq.symm

theorem pe_scale (M : α → β → Int) (r : List α) (c : List β) (w : Int) :
    Pe (fun i j => w*M i j) r c = w^r.length * Pe M r c := by
  induction r generalizing c with
  | nil => simp [Pe]
  | cons x r ih =>
    rw [Pe,Pe,List.length_cons,Int.pow_succ,←tl]
    apply te;intros;rw [ih];ac_rfl

theorem pe_const (z : Int) (r : List α) (c : List β) (h : r.length=c.length) :
    Pe (fun _ _ => z) r c = facI r.length * z^r.length := by
  induction r generalizing c with
  | nil =>
    have : c=[] := by simpa using h.symm
    subst c; simp [Pe,facI]
  | cons x r ih =>
    rw [Pe]
    have e (w) (hw : w ∈ pick c) :
        z*Pe (fun _ _ => z) r w.2 = z*(facI r.length*z^r.length) := by
      have := picked hw
      rw [ih _ (by simp at h;omega)]
    rw [te e,tconst,pickLen,←h,List.length_cons,facI,Int.pow_succ,Int.natCast_succ];ac_rfl

theorem cutMap (f : α → β) (l : List α) (g : List β × List β → Int) :
    tot (cuts (l.map f)) g = tot (cuts l) (fun c => g (c.1.map f,c.2.map f)) := by
  induction l generalizing g with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons,cuts,ta,tm,ih]

theorem filtered (l : List α) (q : α → Bool) (f : α → Int) :
    tot (l.filter q) f = tot l (fun x => if q x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons i l ih => by_cases h : q i=true <;> simp [h,ih]

theorem restrictN (l : List α) (n : Nat) (f : List α × List α → Int)
    (h : ∀ x ∈ cuts l, x.1.length ≠ n → f x = 0) :
    tot (cuts l) f = tot (selectN l n) f := by
  rw [selectN,filtered]
  apply te;intro x hx
  simp only [beq_iff_eq];split
  · rfl
  · exact h x hx (by assumption)

theorem tonce (n m : Nat) (f : Nat → Int) (h : m ≤ n) :
    tot (List.range (n+1)) (fun i => if m=i then f i else 0) = f m := by
  induction n with
  | zero => have : m=0 := by omega
            simp [this,List.range_succ]
  | succ n ih =>
    rw [List.range_succ,ta,tc,tn,Int.add_zero]
    by_cases e : m=n+1
    · rw [tz (l:=List.range (n+1)) (by intro i hi;rw [List.mem_range] at hi;rw [ite_eq_right (by omega)])]
      simp [e]
    · rw [ih (by omega),ite_eq_right e,Int.add_zero]

theorem groupN (l : List α) (f : List α × List α → Int) :
    tot (cuts l) f = tot (List.range (l.length+1)) (fun n => tot (selectN l n) f) := by
  simp only [selectN,filtered,beq_iff_eq]
  rw [tswap]
  apply te;intro p hp
  exact (tonce _ p.1.length (fun _ => f p) (by have := cutLen hp; omega)).symm

theorem sel_len {l : List α} {n : Nat} {p} (h : p ∈ selectN l n) : n+p.2.length=l.length := by
  have := sel_prop h
  rw [←this.2];exact cutLen this.1

theorem summap_flat (l : List α) (f : α → List β) (g : β → Int) :
    tot (l.flatMap f) g = tot l (fun x => tot (f x) g) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, ta,ih,tc]
end

def words (cs : List Color) : Nat → List (List Color)
| 0 => [[]]
| s+1 => cs.flatMap fun c => (words cs s).map (fun w => c::w)

theorem word_sum (cs : List Color) (u v : List Nat) (s : Nat) (f g : List Vec) :
    bridge cs u v s f g =
    tot (words cs s) fun w => pv (f ++ w.map Prod.fst) u * pv (g ++ w.map Prod.snd) v := by
  induction s generalizing f g with
  | zero => simp [words,bridge]
  | succ s ih =>
    rw [bridge,words,summap_flat]
    apply te; intro c _
    rw [tm,ih]
    apply te; intro w _
    simp only [List.map_cons, List.cons_append,pv]
    rw [pe_perm _ List.perm_middle,pe_perm _ (List.perm_middle (a:=c.2))]

theorem pe_slots (cs : List Color) (u v : List Nat) (s : Nat) (hu : u.length=s) (hv : v.length=s) :
    bridge cs u v s [] [] = facI s * Pe (dot cs) u v := by
  induction s generalizing u v with
  | zero =>
    rw [List.length_eq_zero_iff.mp hu,List.length_eq_zero_iff.mp hv];rfl
  | succ s ih =>
    have e (c : Color) :
        bridge cs u v s [c.1] [c.2] = tot (pick u) fun x => tot (pick v) fun y =>
          (c.1 x.1*c.2 y.1)*bridge cs x.2 y.2 s [] [] := by
      rw [word_sum]
      simp only [word_sum,List.nil_append,List.singleton_append,pv,Pe.eq_2]
      simp only [← tr,← tl]
      rw [tswap (words cs s),tswap (pick u)]
      apply te;intro i _
      rw [tswap (words cs s)]
      apply te;intro j _
      apply te;intro w _
      ac_rfl
    rw [bridge]
    simp only [e]
    rw [tswap]
    have a (x) (hx : x ∈ pick u) :
        (tot cs fun c => tot (pick v) fun y =>
          (c.1 x.1*c.2 y.1)*bridge cs x.2 y.2 s [] []) =
          facI s * Pe (dot cs) u v := by
      rw [tswap, pe_perm _ (pick_def _ hx), Pe, ←tl]
      apply te; intro y hy
      rw [tr,ih _ _ (by have := picked hx;omega) (by have := picked hy;omega)]
      change dot cs x.1 y.1 * _ = _
      ac_rfl
    rw [te a,tconst,pickLen,hu,facI,Int.natCast_succ,Int.mul_assoc]

theorem bridge_front (cs : List Color) (u v : List Nat) (s : Nat) (a b f g : List Vec) :
    bridge cs u v s (a++f) (b++g) =
    tot (selectN u a.length) (fun i => tot (selectN v b.length) fun j =>
      (pv a i.1 * pv b j.1)*bridge cs i.2 j.2 s f g) := by
  simp only [word_sum, pv, List.append_assoc]
  have cut (a f : List Vec) (u : List Nat) :
      pv (a++f) u = tot (selectN u a.length) (fun i => pv a i.1 * pv f i.2) := by
    unfold pv
    rw [pe_app];apply restrictN;intro i _ h;rw [pe_deg _ a i.1 (Ne.symm h), Int.zero_mul]
  unfold pv at cut
  simp only [cut a _ u,cut b _ v,← tr,←tl]
  rw [tswap (words cs s),tswap (selectN u _)]
  apply te;intro i _
  rw [tswap (words cs s)]
  apply te;intro j _
  apply te;intro w _
  ac_rfl

theorem bridge_const (cs : List Color) (u v : List Nat) (s i j : Nat) (f g : List Vec) :
    bridge cs u v s (slots i f) (slots j g) =
      facI i * facI j * tot (selectN u i) (fun x => tot (selectN v j) fun y =>
        bridge cs x.2 y.2 s f g) := by
  unfold slots
  rw [bridge_front, List.length_replicate,List.length_replicate]
  have ones (n : Nat) (z : List Nat) (e : z.length=n) :
      pv (List.replicate n (fun _ => 1)) z=facI n := by
    have eq : (List.replicate n (fun _ : Nat => (1:Int))) =
        (List.range n).map (fun _ => (fun _ => 1)) := by
      clear e
      induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ, List.range_succ_eq_map, List.map_cons, List.map_map]; congr 1
    rw [pv,eq,pe_map,pe_const _ _ _ (by simp [e])]
    simp [Int.one_pow]
  simp only [←tl]
  apply te;intro x hx;apply te;intro y hy
  rw [ones _ _ (sel_prop hx).2,ones _ _ (sel_prop hy).2]

section
variable {k a : Nat}

def cr (B : Kernel k a) : Vtx → Vtx → Int
| .O i, .O j => dot B.colors i j
| .E x, .O j => B.F x j
| .O i, .E y => B.F y i
| _, _ => 0

def extras (B : Kernel k a) (X Y : List Tag) (u v : List Nat) :=
  Pe (cr B) (X.map Vtx.E ++ u.map Vtx.O) (Y.map Vtx.E ++ v.map Vtx.O)

theorem extras_eq (B : Kernel k a) (X Y : List Tag) (u v : List Nat) :
    extras B X Y u v =
    tot (selectN u Y.length) (fun x => tot (selectN v X.length) fun y =>
       (pv (Y.map B.F) x.1 * pv (X.map B.F) y.1) * Pe (dot B.colors) x.2 y.2) := by
  unfold extras
  rw [pe_app]
  have fix : ∀ z ∈ Y.map Vtx.E, ∀ a b, z ∈ a →
      Pe (cr B) (X.map Vtx.E) a * Pe (cr B) (u.map Vtx.O) b = 0 := by
    intro z hz a b h
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
    rw [pe_czero h (M:=cr B) (u:=X.map Vtx.E) (by
      intro t ht;obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht;rfl),Int.zero_mul]
  have e := cutFix [] (Y.map Vtx.E) (v.map Vtx.O)
    (fun a b => Pe (cr B) (X.map Vtx.E) a * Pe (cr B) (u.map Vtx.O) b) (by simp) fix
  simp only [List.nil_append] at e
  rw [e,cutMap,tswap (selectN u _)]
  apply Eq.trans (restrictN _ _ _ ?_)
  · apply te;intro y _
    simp only [pe_capp (cr B) (u.map Vtx.O) (Y.map Vtx.E), ←tl]
    rw [cutMap]
    apply Eq.trans (restrictN _ _ _ ?_)
    · apply te;intro x _
      simp only [pv,pe_map,pe_cm]
      rw [pe_flip (fun i j => cr B (.O i) (.E j))]
      simp only [cr]
      ac_rfl
    · intro x _ h
      simp only
      rw [pe_deg _ (x.1.map Vtx.O) (Y.map Vtx.E) (by simpa using h)];simp
  · intro y _ h
    simp only
    rw [pe_deg _ (X.map Vtx.E) (y.1.map Vtx.O) (by simpa using Ne.symm h),Int.zero_mul]

theorem extras_factor (B : Kernel k a) (X Y : List Tag) (u v : List Nat) (s : Nat)
    (hu : Y.length+s=u.length) (hv : X.length+s=v.length) :
    bridge B.colors u v s (Y.map B.F) (X.map B.F) =
    facI s * extras B X Y u v := by
  have h := bridge_front B.colors u v s (Y.map B.F) (X.map B.F) [] []
  simp only [List.append_nil,List.length_map] at h
  rw [h,extras_eq]
  simp only [←tl]
  apply te;intro x hx; apply te; intro y hy
  rw [pe_slots _ _ _ s (by have := sel_len hx;omega) (by have := sel_len hy;omega)]
  ac_rfl

theorem extras_zero (B : Kernel k a) (X Y : List Tag) (u v : List Nat)
    (h : u.length < Y.length) : extras B X Y u v = 0 := by
  rw [extras_eq];apply tz;intro x hx;have := sel_len hx;omega

def ww (B : Kernel k a) : Vtx → Vtx → Int
| .E x, .E y => 2*B.W x y
| _, _ => 0

def remM (B : Kernel k a) (i j : Vtx) := ww B i j + cr B i j
def baseM (B : Kernel k a) : Vtx → Vtx → Int
| .C, .C | .O _, .C | .C, .O _ | .O _, .O _ => B.c
| _, _ => 0

def restPe (B : Kernel k a) (X Y : List Tag) (u v : List Nat) :=
  Pe (remM B) (X.map Vtx.E ++ u.map Vtx.O) (Y.map Vtx.E ++ v.map Vtx.O)

theorem rest_split (B : Kernel k a) (X Y : List Tag) (u v : List Nat) :
    restPe B X Y u v =
    tot (cuts X) (fun x => tot (cuts Y) fun y =>
      Pe (fun i j => 2*B.W i j) x.1 y.1 * extras B x.2 y.2 u v) := by
  have e := pe_split (ww B) (cr B) [] (u.map Vtx.O) (X.map Vtx.E)
      [] (v.map Vtx.O) (Y.map Vtx.E) (by simp) (by
        intro i hi j; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi; cases j <;> rfl)
      (by simp) (by intro j hj i;obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj;cases i <;> rfl)
  simp only [List.nil_append,cutMap] at e
  unfold restPe remM
  rw [pe_perm _ List.perm_append_comm,pe_cp _ _ List.perm_append_comm,e]
  apply te;intro x _;apply te;intro y _
  simp only [pe_map,pe_cm,ww,extras]
  rw [pe_perm (cr B) List.perm_append_comm,pe_cp (cr B) _ List.perm_append_comm]

def cap (m : Nat) (u : List Nat) := List.replicate (m+1) Vtx.C ++ u.map Vtx.O

theorem cap_eq (B : Kernel k a) (m n : Nat) (u v : List Nat) :
    Pe (baseM B) (cap m u) (cap n v) =
      if m+u.length=n+v.length then facI (m+u.length+1)*B.c^(m+u.length+1) else 0 := by
  have l (s) (z : List Nat) : (cap s z).length=s+z.length+1 := by simp [cap];omega
  split
  · have eq : Pe (baseM B) (cap m u) (cap n v) =
        Pe (fun _ _ => B.c) (cap m u) (cap n v) := by
      apply pe_eq
      intro i hi j hj
      simp only [cap,List.mem_append,List.mem_replicate,List.mem_map] at hi hj
      rcases hi with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> rcases hj with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> rfl
    rw [eq,pe_const _ _ _ (by rw [l,l];omega),l]
  · apply pe_deg; rw [l,l];omega

def caps (B : Kernel k a) (m n : Nat) : Int :=
  if m=n then facI (m+1)*B.c^(m+1) else 0

theorem const_split (B : Kernel k a) (x y : Term) (u v : List Nat) :
    Pe (clean B) (x.vs ++ u.map Vtx.O) (y.vs ++ v.map Vtx.O) =
    tot (cuts u) (fun r => tot (cuts v) fun c =>
      caps B (x.m+r.1.length) (y.m+c.1.length) * restPe B x.xs y.xs r.2 c.2) := by
  have full : clean B = fun i j => baseM B i j + remM B i j := by
    funext i j;cases i <;> cases j <;> simp [clean,baseM,remM,ww,cr]
  have e := pe_split (baseM B) (remM B)
    (List.replicate (x.m+1) Vtx.C) (x.xs.map Vtx.E) (u.map Vtx.O)
    (List.replicate (y.m+1) Vtx.C) (y.xs.map Vtx.E) (v.map Vtx.O)
    (by intro i hi j;rw [(List.mem_replicate.mp hi).2];cases j <;> rfl)
    (by intro i hi j;obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi; cases j <;> rfl)
    (by intro j hj i;rw [(List.mem_replicate.mp hj).2];cases i <;> rfl)
    (by intro j hj i;obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj;cases i <;> rfl)
  simp only [cutMap] at e
  rw [Term.vs,Term.vs,full,e]
  apply te;intro r _;apply te;intro c _
  exact congrArg (· * restPe B _ _ r.2 c.2) (cap_eq B x.m y.m r.1 c.1)

end

end Krawtchouk.Odd.Family

namespace Krawtchouk.Odd.Family
open Krawtchouk.More
open scoped Classical
set_option maxHeartbeats 3000000

/-! ## Counting the four kinds of matches -/

def crossSum (p : Params) (B : Kernel p.k p.a) (i j : Nat) (X Y : List Tag) :=
  tot (selectN (os p) i) fun u => tot (selectN (os p) j) fun v =>
    extras B X Y u.2 v.2

/-- Grouped contribution with i and j omitted odd labels, and l
even-even matches. The next two identities explain the factorials. -/
def layer (p : Params) (B : Kernel p.k p.a) (x y : Term) (i j l : Nat) : Int :=
  x.w * y.w * caps B (x.m+i) (y.m+j) * 2^l *
    tot (selectN x.xs l) (fun a => tot (selectN y.xs l) fun b =>
      Pe B.W a.1 b.1 * crossSum p B i j a.2 b.2)

theorem ordered_slots (p : Params) (B : Kernel p.k p.a) (i j s : Nat) (X Y : List Tag)
    (hu : i+Y.length+s=p.A) (hv : j+X.length+s=p.A) :
    productP p B i j s X Y = (facI i*facI j*facI s)*crossSum p B i j X Y := by
  rw [productP,bridge_const,crossSum,Int.mul_assoc (facI i*facI j)]
  congr 1
  simp only [← tl]
  apply te;intro u h;apply te;intro v g
  have e := sel_len h
  have d := sel_len g
  simp only [os,List.length_range] at e d
  apply extras_factor <;> omega

theorem layer_eq (p : Params) (B : Kernel p.k p.a) (x y : Term) (q i j s l : Nat)
    (hx : WeightBound p x) (hy : WeightBound p y) (u : x.m+i=q) (v : y.m+j=q) (w : i+j+s=q+l) :
    (facI i*facI j*facI s)*layer p B x y i j l =
    x.w*y.w * (facI (q+1)*B.c^(q+1)) * 2^l * mid p B i j s l x.xs y.xs := by
  rw [layer, u, v, caps,ite_eq_left rfl,mid,Int.mul_left_comm]
  congr 1
  simp only [←tl]
  apply te;intro a ha;apply te;intro b hb
  have := sel_len ha
  have := sel_len hb
  have := hx.1
  have := hy.1
  rw [ordered_slots _ _ i j s _ _ (by omega) (by omega),Int.mul_left_comm]

theorem layer_zero (p : Params) (B : Kernel p.k p.a) (x y : Term) (i j l : Nat)
    (hy : WeightBound p y) (lt : y.m+j+l < i+j) : layer p B x y i j l = 0 := by
  unfold layer
  rw [Int.mul_eq_zero];right
  apply tz;intro a _
  apply tz;intro b hb
  rw [Int.mul_eq_zero];right
  unfold crossSum
  apply tz;intro u hu;apply tz;intro v _
  have := hy.1
  have := sel_len hb
  have e := sel_len hu
  simp only [os,List.length_range] at e
  apply extras_zero;omega

theorem rest_group {k a} (B : Kernel k a) (X Y : List Tag) (u v : List Nat) :
    restPe B X Y u v =
    tot (List.range (X.length+1)) fun l => 2^l *
      tot (selectN X l) fun a => tot (selectN Y l) fun b =>
        Pe B.W a.1 b.1 * extras B a.2 b.2 u v := by
  rw [rest_split,groupN]
  apply te;intro l _
  rw [← tl];apply te;intro i hi
  rw [restrictN Y l _ (by
    intro j _ h;rw [pe_deg _ i.1 j.1 (by rw [(sel_prop hi).2];omega),Int.zero_mul]),←tl]
  apply te;intro j _
  rw [pe_scale,(sel_prop hi).2,Int.mul_assoc]

theorem reorder {α β γ δ : Type} (a : List α) (b : List β) (d : List δ)
    (c : δ → List γ) (f : α → β → δ → γ → Int) :
    (tot a fun i => tot b fun j => tot d fun l => tot (c l) fun x => f i j l x)
    = tot d fun l => tot (c l) fun x => tot a fun i => tot b fun j => f i j l x := by
  simp only [tswap b d,tswap a d]
  apply te;intro l _
  simp only [tswap b (c l),tswap a (c l)]

theorem weighted_sum (p : Params) (B : Kernel p.k p.a) (x y : Term) :
    weightedPermanent p B x y = tot (List.range (p.A+1)) (fun i =>
      tot (List.range (p.A+1)) (fun j =>
        tot (List.range (x.xs.length+1)) fun l => layer p B x y i j l)) := by
  rw [weightedPermanent,lab,const_split,groupN]
  have len : (os p).length = p.A := List.length_range
  rw [len,←tl]
  apply te;intro i _
  have g (r : List Nat × List Nat) := groupN (os p)
    (fun c => caps B (x.m+r.1.length) (y.m+c.1.length) * restPe B x.xs y.xs r.2 c.2)
  simp only [g,len]
  rw [tswap,←tl]
  apply te;intro j _
  simp only [rest_group,←tl]
  rw [reorder _ _ _ (selectN x.xs)]
  apply te;intro l _
  simp only [layer,crossSum,←tl]
  apply te;intro a _
  simp only [tswap (selectN (os p) j) (selectN y.xs l),
    tswap (selectN (os p) i) (selectN y.xs l)]
  apply te;intro b _
  apply te;intro r hr
  apply te;intro c hc
  rw [(sel_prop hr).2,(sel_prop hc).2]
  ac_rfl

end Krawtchouk.Odd.Family

namespace Krawtchouk.Odd.Family
open Krawtchouk.More
open scoped Classical
set_option maxHeartbeats 3000000

/-! ## Dyadic moments in the two odd index sets -/

private theorem pickD (f : Vec) (G : FunL) (l : List Nat) :
    D f G l = tot (pick l) (fun p => f p.1 * G p.2) := by
  induction l generalizing G with
  | nil => rfl
  | cons i l ih => rw [D,ih,pick,tc,tm]; rfl

private theorem peJ (M : Mat) (r c : List Nat) : Pe M r c = J M c r := by
  induction c generalizing r with
  | nil => cases r <;> simp [Pe,J,E,pick]
  | cons j c ih =>
    rw [pe_flip,Pe,J,pickD]
    apply te; intro x _
    rw [←ih,pe_flip M]
    rfl

private def wf (fs : List Vec) (i : Nat) : Int := (fs.map (fun f => f i)).prod
private def okay (p : Params) (fs : List Vec) := ∀ f ∈ fs, good p.k f
private def smooth (p : Params) (fs : List Vec) :=
  ∀ f ∈ fs, flat p.k f ∧ f 0 % 2 = 1
private def gOne : Vec := fun _ => 1

private theorem gConst (p : Params) : good p.k gOne := by intro a j _; simp [gOne]
private theorem fConst (p : Params) : flat p.k gOne := by intro a j _; simp [gOne]

private theorem wfV (n e : Nat) (fs : List Vec) (h : ∀ f ∈ fs, Varies f n e) :
    Varies (wf fs) n e := by
  induction fs with
  | nil => intro a j _; simp [wf]
  | cons f fs ih =>
    exact varProd _ _ _ _ (h f (by simp)) (ih (by intro g hg; exact h g (by simp [hg])))

private theorem mLead (p : Params) (fs : List Vec) (h : okay p fs) (n : fs.length=p.A) :
    ∃ z : Int, pv fs (os p) = sf (p.A-1) * S (wf fs) p.A + 2^p.A*z := by
  let M : Mat := fun i => fs[i]?.getD gOne
  have g (i : Nat) : good p.k (M i) := by
    unfold M
    cases he : fs[i]? with
    | none => exact gConst p
    | some f =>
      obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp he
      exact h f (e ▸ List.getElem_mem hi)
  have em : (os p).map M = fs := by
    apply List.ext_getElem
    · simp [os,n]
    · intro i hi hj
      simp [M,os,List.getElem?_eq_getElem hj]
  have pos : 0 < p.A := Nat.pow_pos (by decide)
  have len : (os p).length=p.A := List.length_range
  have hm (l : List Nat) : (2:Int)^(p.k-1) ∣ moment M (os p) l := by
    apply sumDiv (wt M l) p.A _ _ (Nat.le_refl _)
    induction l with
    | nil => intro a j _; simp [wt]
    | cons i l ih => exact varProd _ _ _ _ (g i) ih
  obtain ⟨z,hz⟩ := leading M _ _ hm (os p) (List.length_pos_iff.mp (by omega)) (by rw [len]; exact Nat.le_refl _)
  have w : wt M (os p) = wf fs := by
    funext j; unfold wt wf; rw [←em,List.map_map]; rfl
  rw [len, ←same _ _ _ rfl, ←peJ] at hz
  change Pe M (os p) (os p) - sf (p.A-1)*S (wt M (os p)) p.A = _ at hz
  rw [w] at hz
  have e : pv fs (os p) = Pe M (os p) (os p) := by
    unfold pv; rw [←em,pe_map]
  exact ⟨z,by rw [e]; omega⟩

private theorem mPos (p : Params) : 0 < p.A := Nat.pow_pos (by decide)

private theorem mFac (p : Params) : ∃ x : Int,
    (2:Int)^(p.k-1)*sf (p.A-1) = 2^(p.A-1)*x ∧ x%2=1 := by
  have pos := mPos p
  obtain ⟨x,hx,ox⟩ := facAux (p.k-1) (p.A-1) (show p.A-1 < p.A by omega)
  exact ⟨x,hx,ox.mp (show p.A-1+1=p.A by omega)⟩

private theorem mPow (p : Params) : (2:Int)^p.A = 2^(p.A-1)*2 := by
  have pos := mPos p
  conv => lhs; rw [show p.A=p.A-1+1 by omega,Int.pow_succ]

private theorem pv_dvd (p : Params) (fs : List Vec) (h : okay p fs) :
    (2:Int)^(p.A-1) ∣ pv fs (os p) := by
  by_cases n : fs.length=p.A
  · obtain ⟨z,hz⟩ := mLead p fs h n
    obtain ⟨t,ht⟩ := sumDiv (wf fs) p.A (wfV _ _ _ h) (p.k-1) (Nat.le_refl _)
    obtain ⟨x,hx,_⟩ := mFac p
    change S (wf fs) p.A = _ at ht
    rw [hz,ht,mPow,←Int.mul_assoc,Int.mul_comm (sf _),hx]
    exact ⟨x*t+2*z,by grind only⟩
  · rw [pv,pe_deg _ _ _ (by simpa [os] using n)]; exact Int.dvd_zero _

private theorem mExtra (p : Params) (f : Vec) (hf : flat p.k f) (he : f 0%2=0) :
    (2:Int)^p.A ∣ sf (p.A-1) * S f p.A := by
  obtain ⟨z,hz⟩ := sumBound f p.A 1 hf (p.k-1) (Nat.le_refl _)
  obtain ⟨x,hx,_⟩ := mFac p
  rw [Int.pow_succ] at hz
  have e : S f p.A = 2^(p.k-1)*(2*(z+f 0/2)) := by
    have ep : f 0=2*(f 0/2) := by omega
    change S f p.A - _ = _ at hz
    grind only
  rw [e,←Int.mul_assoc,Int.mul_comm (sf _),hx,mPow]
  exact ⟨x*(z+f 0/2),by grind only⟩

private theorem pv_extra (p : Params) (fs : List Vec) (h : okay p fs)
    (hf : flat p.k (wf fs)) (he : wf fs 0%2=0) :
    (2:Int)^p.A ∣ pv fs (os p) := by
  by_cases n : fs.length=p.A
  · obtain ⟨z,hz⟩ := mLead p fs h n
    rw [hz]; exact Int.dvd_add (mExtra p _ hf he) ⟨z,rfl⟩
  · rw [pv,pe_deg _ _ _ (by simpa [os] using n)]; exact Int.dvd_zero _

private theorem pv_exact (p : Params) (fs : List Vec) (h : okay p fs) (n : fs.length=p.A)
    (hf : flat p.k (wf fs)) (he : wf fs 0%2=1) :
    Exact (pv fs (os p)) (p.A-1) := by
  obtain ⟨u,hu⟩ := mLead p fs h n
  obtain ⟨z,hz⟩ := sumBound _ p.A 1 hf (p.k-1) (Nat.le_refl _)
  obtain ⟨x,hx,ox⟩ := mFac p
  rw [Int.pow_succ] at hz
  have e : S (wf fs) p.A = 2^(p.k-1)*(2*z+wf fs 0) := by
    change S (wf fs) p.A - _ = _ at hz
    grind only
  rw [hu,e,←Int.mul_assoc,Int.mul_comm (sf _),hx,mPow]
  let y := x * (2*z+wf fs 0) + 2*u
  have odd : y%2=1 := by unfold y; rw [Int.add_emod,Int.mul_emod,ox]; omega
  exact ⟨y/2,by rw [show 2*(y/2)+1=y by omega]; unfold y; grind only⟩

private theorem flGood (p : Params) {f : Vec} (h : flat p.k f) : good p.k f := by
  intro a j hj
  refine Int.dvd_trans ?_ (h a j hj)
  rw [Nat.add_zero, Int.pow_succ _ (a+1)]
  exact Int.dvd_mul_right _ _

private theorem good_oz (p : Params) : good p.k oz := by
  intro a j _
  simp only [oz,Int.natCast_add,Int.natCast_pow,show ((2:Nat):Int)=2 by rfl,Nat.add_zero,Int.pow_succ]
  exact ⟨1,by grind only⟩

private theorem wfAppend (l r : List Vec) : wf (l++r) = fun j => wf l j * wf r j := by
  funext j; simp [wf]

private theorem flTimes (p : Params) {f g : Vec} (h : good p.k f) (k : flat p.k g)
    (z : g 0%2=0) : flat p.k (fun j => f j * g j) := by
  intro a j hj
  obtain ⟨x,hx⟩ := h a j hj
  obtain ⟨y,hy⟩ := k a j hj
  have w := parity (flGood p k) (j+2^a) hj
  have u : g (j+2^a)=2*(g (j+2^a)/2) := by omega
  rw [Nat.add_zero] at hx
  rw [Int.pow_succ _ (a+1)] at hy ⊢
  exact ⟨x*(g (j+2^a)/2) + f j*y,by dsimp; grind only⟩

private theorem tail_one (p : Params) (fs : List Vec) (h : smooth p fs) :
    flat p.k (wf fs) ∧ wf fs 0%2=1 := by
  refine ⟨wfV _ _ _ (fun f hf => (h f hf).1),?_⟩
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change f 0 * wf fs 0 %2=1
    rw [Int.mul_emod,(h f (by simp)).2,ih (by intro g hg; exact h g (by simp [hg]))]
    decide

private theorem changeTail (p : Params) (fs xs ys : List Vec) (h : okay p fs)
    (hx : smooth p xs) (hy : smooth p ys) (len : xs.length=ys.length) :
    (2:Int)^p.A ∣ pv (fs++xs) (os p) - pv (fs++ys) (os p) := by
  by_cases n : (fs++xs).length = p.A
  · have n' : (fs++ys).length=p.A := by simp only [List.length_append] at n ⊢; omega
    have both (zs : List Vec) (hz : smooth p zs) : okay p (fs++zs) := by
      intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact h f hf
      · exact flGood p (hz f hf).1
    obtain ⟨x,ex⟩ := mLead p _ (both xs hx) n
    obtain ⟨y,ey⟩ := mLead p _ (both ys hy) n'
    obtain ⟨a,b⟩ := tail_one p xs hx
    obtain ⟨c,d⟩ := tail_one p ys hy
    let g := fun j => wf xs j - wf ys j
    have vg : flat p.k g := by
      intro i j hj
      obtain ⟨v,hv⟩ := Int.dvd_sub (a i j hj) (c i j hj)
      exact ⟨v,by unfold g; omega⟩
    let f := fun j => wf fs j * g j
    have vf : flat p.k f := flTimes p (wfV _ _ _ h) vg (by unfold g; omega)
    have even : f 0%2=0 := by
      unfold f; rw [Int.mul_emod,show g 0%2=0 by unfold g; omega]; simp
    obtain ⟨u,hu⟩ := mExtra p f vf even
    have eq (m : Nat) : S f m = S (wf (fs++xs)) m - S (wf (fs++ys)) m := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [stepS,stepS _ m,stepS _ m,ih,wfAppend,wfAppend]
        unfold f g; grind only
    rw [eq,Int.mul_sub] at hu
    exact ⟨u+x-y,by rw [ex,ey]; grind only⟩
  · have n' : (fs++ys).length≠p.A := by simp only [List.length_append] at n ⊢; omega
    rw [pv,pv,pe_deg _ _ _ (by simpa [os] using n),pe_deg _ _ _ (by simpa [os] using n'),
      Int.sub_self]
    exact Int.dvd_zero _

private theorem pairFlat (p : Params) {f g : Vec} (h : good p.k f) (k : good p.k g)
    (a : f 0%2=0) (b : g 0%2=0) : flat p.k (fun j => f j * g j) := by
  intro d j hj
  obtain ⟨x,hx⟩ := h d j hj
  obtain ⟨y,hy⟩ := k d j hj
  have pg := parity k (j+2^d) hj
  have pf := parity h j (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hj)
  have u : g (j+2^d)=2*(g (j+2^d)/2) := by omega
  have v : f j=2*(f j/2) := by omega
  rw [Nat.add_zero] at hx hy
  rw [Int.pow_succ _ (d+1)]
  exact ⟨x*(g (j+2^d)/2) + (f j/2)*y,by dsimp; grind only⟩

private theorem oz2 (p : Params) : flat p.k (fun j => oz j * oz j) := by
  intro a j _
  simp only [oz,Int.natCast_add,Int.natCast_pow,show ((2:Nat):Int)=2 by rfl,Int.pow_succ]
  exact ⟨2*(j:Int)+2^a+1,by grind only⟩

private theorem flat_rep (p : Params) (q : Nat) (h : 2 ∣ q) :
    flat p.k (wf (List.replicate q oz)) := by
  obtain ⟨n,rfl⟩ := h
  induction n with
  | zero => exact fConst p
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,List.replicate_succ,List.replicate_succ]
    change flat p.k (wf ([oz,oz] ++ List.replicate (2*n) oz))
    rw [wfAppend]
    exact varProd _ _ _ _ (by
      change flat p.k (wf [oz,oz])
      have e : wf [oz,oz] = fun j => oz j * oz j := by funext; simp [wf]
      rw [e]; exact oz2 p) ih

private theorem lead_four (p : Params) (q : Nat) (hq : p.lead q) : 4 ∣ q := by
  have := p.ha
  rcases hq with h | h <;> rw [h]
  · exact Nat.pow_dvd_pow 2 p.ha
  · exact Nat.pow_dvd_pow 2 (by omega : 2 ≤ p.a+p.b)

private theorem mapGood (p : Params) (B : Kernel p.k p.a) (xs : List Tag) :
    okay p (xs.map B.F) := by
  intro f hf
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hf
  exact B.Fgood _

private theorem fromNormal (p : Params) (B : Kernel p.k p.a) (xs : List Tag)
    (hn : ∀ x ∈ xs, ∃ n, x = Tag.base n) : smooth p (xs.map B.F) := by
  intro f hf
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
  obtain ⟨n,rfl⟩ := hn x hx
  exact ⟨B.Fflat n,B.Fodd n⟩

private theorem gAppend {p : Params} {xs ys : List Vec} (hx : okay p xs) (hy : okay p ys) :
    okay p (xs++ys) := by
  intro f hf
  exact (List.mem_append.mp hf).elim (hx f) (hy f)

private theorem gRep {p : Params} {f : Vec} (h : good p.k f) (i : Nat) :
    okay p (List.replicate i f) := by
  intro g hg
  rw [(List.mem_replicate.mp hg).2]; exact h

private theorem gCons {p : Params} {fs : List Vec} {f : Vec} (h : good p.k f) (w : okay p fs) :
    okay p (f::fs) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact h
  · exact w g hg

theorem diag_dvd (p : Params) (B : Kernel p.k p.a) (q : Nat) (X : List Tag)
    (_hX : q+X.length=p.A) :
    (2:Int)^(p.A-1) ∣ diagP p B q X :=
  pv_dvd p _ (gAppend (gRep (good_oz p) q) (mapGood p B X))

theorem diag_exact (p : Params) (B : Kernel p.k p.a) (q : Nat) (X : List Tag)
    (hq : p.lead q) (hX : q+X.length=p.A) (hn : Normal X) :
    Exact (diagP p B q X) (p.A-1) := by
  obtain ⟨f,g⟩ := tail_one p _ (fromNormal p B X hn.1)
  have q2 : 2 ∣ q := Nat.dvd_trans (by decide : 2 ∣ 4) (lead_four p q hq)
  apply pv_exact p _ (gAppend (gRep (good_oz p) q) (mapGood p B X)) (by simpa using hX)
  · rw [wfAppend]; exact varProd _ _ _ _ (flat_rep p q q2) f
  · rw [wfAppend]
    have u : wf (List.replicate q oz) 0=1 := by simp [wf,oz,Int.one_pow]
    dsimp only
    rw [u,Int.one_mul]; exact g

private theorem gColor (p : Params) (B : Kernel p.k p.a) (c : Color) (h : c ∈ B.colors) :
    good p.k c.1 ∧ good p.k c.2 := by
  rcases List.mem_cons.mp h with rfl | hc
  · exact ⟨varProd _ _ _ _ (by intro a j _; simp) (good_oz p),good_oz p⟩
  · exact ⟨(B.valid c hc).1,(B.valid c hc).2.1⟩

private theorem bridge_dvd (p : Params) (B : Kernel p.k p.a) (s : Nat) (fs gs : List Vec)
    (h : okay p fs) (k : okay p gs) :
    (2:Int)^(2*(p.A-1)) ∣ bridge B.colors (os p) (os p) s fs gs := by
  induction s generalizing fs gs with
  | zero =>
    rw [bridge,show 2*(p.A-1)=(p.A-1)+(p.A-1) by omega, Int.pow_add]
    exact Int.mul_dvd_mul (pv_dvd p fs h) (pv_dvd p gs k)
  | succ s ih =>
    rw [bridge]
    apply td
    intro c hc
    have t := gColor p B c hc
    exact ih _ _ (gCons t.1 h) (gCons t.2 k)

private theorem bridge_change (p : Params) (B : Kernel p.k p.a) (s : Nat)
    (fs gs xs ys : List Vec) (h : okay p fs) (k : okay p gs)
    (hx : smooth p xs) (hy : smooth p ys) (len : xs.length=ys.length) :
    (2:Int)^(2*(p.A-1)+1) ∣ bridge B.colors (os p) (os p) s fs (gs++xs) -
      bridge B.colors (os p) (os p) s fs (gs++ys) := by
  induction s generalizing fs gs with
  | zero =>
    rw [bridge,bridge,←Int.mul_sub,show 2*(p.A-1)+1=(p.A-1)+p.A by have := mPos p; omega,Int.pow_add]
    exact Int.mul_dvd_mul (pv_dvd p fs h) (changeTail p gs xs ys k hx hy len)
  | succ s ih =>
    rw [bridge,bridge]
    have sub {α : Type} (l : List α) (f g : α → Int) :
        tot l f - tot l g = tot l (fun x => f x - g x) := by
      induction l with
      | nil => rfl
      | cons x l ih => rw [tc,tc,tc,←ih]; omega
    rw [sub]
    apply td
    intro c hc
    have t := gColor p B c hc
    exact ih _ _ (gCons t.1 h) (gCons t.2 k)

private theorem wPair (p : Params) (B : Kernel p.k p.a) (x y : Tag) (v : List Tag) :
    2 ∣ Pe B.W [x,y] v := by
  by_cases h : v.length=2
  · match v with
    | [z,t] =>
      obtain ⟨a,ha⟩ := B.Wpar x z
      obtain ⟨b,hb⟩ := B.Wpar y t
      obtain ⟨c,hc⟩ := B.Wpar x t
      obtain ⟨d,hd⟩ := B.Wpar y z
      simp [Pe,pick]
      exact ⟨a*B.W y t + b*x.w*z.w + c*B.W y z + d*x.w*t.w + x.w*y.w*z.w*t.w,
        by grind only⟩
    | [] | [_] | _::_::_::_ => simp at h
  · rw [pe_deg _ _ _ (by simp; omega)]; exact Int.dvd_zero _

private theorem wBound (p : Params) (B : Kernel p.k p.a) (u v : List Tag) :
    (2:Int)^(u.length/2) ∣ Pe B.W u v := by
  match u with
  | [] => simp
  | [_] => simp
  | x::y::u =>
    change _ ∣ Pe B.W ([x,y]++u) v
    rw [List.length_cons,List.length_cons,show (u.length+1+1)/2=u.length/2+1 by omega,
      Int.pow_succ', pe_app]
    apply td; intro c _
    exact Int.mul_dvd_mul (wPair p B x y _) (wBound p B u c.2)

private theorem select0 {α : Type} (xs : List α) : selectN xs 0 = [([],xs)] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [selectN,cuts,List.filter_append,List.filter_map,List.filter_map]
    simp [Function.comp_def]
    have z : (cuts xs).filter (fun _ => false) = [] := by
      apply List.filter_eq_nil_iff.mpr; simp
    rw [z,List.map_nil,List.nil_append]
    change List.map _ (selectN xs 0) = _
    rw [ih]
    rfl

private theorem select1 {α : Type} (xs : List α) :
    selectN xs 1 = (pick xs).map (fun p => ([p.1],p.2)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [selectN,cuts,List.filter_append,List.filter_map,List.filter_map]
    change List.map _ (selectN xs 0) ++ List.map _ (selectN xs 1) = _
    rw [select0,ih,pick,List.map_cons,List.map_cons,List.map_map,List.map_map]
    rfl

private theorem pickW (xs : List Tag) :
    tot (pick xs) (fun p => p.1.w) = (xs.map Tag.w).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [pick,tc,tm,List.map_cons,List.sum_cons,ih]

private theorem pp_dvd (p : Params) (B : Kernel p.k p.a) (i j s : Nat) (X Y : List Tag) :
    (2:Int)^(2*(p.A-1)) ∣ productP p B i j s X Y :=
  bridge_dvd p B s _ _ (gAppend (gRep (gConst p) _) (mapGood p B Y))
    (gAppend (gRep (gConst p) _) (mapGood p B X))

private theorem innerPick (p : Params) (B : Kernel p.k p.a) (i j s : Nat) (X : List Tag)
    (hn : Normal X) (y : Tag) (Y : List Tag) :
    (2:Int)^(2*(p.A-1)+1) ∣
      tot (pick X) (fun x => B.W x.1 y * productP p B i j s x.2 Y) := by
  let gs := List.replicate j gOne
  let fs := slots i (Y.map B.F)
  let rest := List.replicate (X.length-1) gOne
  let P := bridge B.colors (os p) (os p) s fs (gs++rest)
  have hf : okay p fs := gAppend (gRep (gConst p) _) (mapGood p B Y)
  have hg : okay p gs := gRep (gConst p) _
  have hr : smooth p rest := by
    intro f h
    rw [(List.mem_replicate.mp h).2]
    exact ⟨fConst p,rfl⟩
  have hp : (2:Int)^(2*(p.A-1)) ∣ P :=
    bridge_dvd p B s _ _ hf (gAppend hg (gRep (gConst p) _))
  let R (x : Tag × List Tag) := B.W x.1 y * productP p B i j s x.2 Y - x.1.w * (y.w * P)
  have d : (2:Int)^(2*(p.A-1)+1) ∣ tot (pick X) R := by
    apply td
    rintro ⟨x,t⟩ ht
    have v := pickProp ht
    have nt := fromNormal p B t (by
      intro a ha
      exact hn.1 a (v.mem_iff.mpr (by simp [ha])))
    have len := v.length_eq
    have le : (t.map B.F).length=rest.length := by simp [rest,len]
    have m : (2:Int)^(2*(p.A-1)+1) ∣ productP p B i j s t Y - P :=
      bridge_change p B s _ _ _ _ hf hg nt hr le
    have r : (2:Int)^(2*(p.A-1)+1) ∣ (B.W x y - x.w*y.w)*P := by
      rw [Int.pow_succ']; exact Int.mul_dvd_mul (B.Wpar _ _) hp
    obtain ⟨z,hz⟩ := Int.dvd_add (Int.dvd_mul_of_dvd_right (b:=B.W x y) m) r
    exact ⟨z,by dsimp only [R]; rw [←hz]; grind only⟩
  have e : (2:Int)^(2*(p.A-1)+1) ∣ tot (pick X) (fun x => x.1.w * (y.w * P)) := by
    rw [tr,pickW,Int.pow_succ']
    exact Int.mul_dvd_mul hn.2 (Int.dvd_mul_of_dvd_right hp)
  have dd := Int.dvd_add d e
  rw [←tadd] at dd
  simpa only [R, Int.sub_add_cancel] using dd

theorem mid_dvd (p : Params) (B : Kernel p.k p.a) (i j s l : Nat) (X Y : List Tag)
    (_si : i+Y.length+s = p.A+l) (_sj : j+X.length+s = p.A+l) :
    (2:Int)^(l/2 + 2*(p.A-1) + (if l=1 ∧ Normal X ∧ Normal Y then 1 else 0)) ∣
      mid p B i j s l X Y := by
  split
  · rename_i h
    rcases h with ⟨rfl,hx,_⟩
    unfold mid
    rw [select1,select1,tm]
    simp only [tm,Pe,pick,tc,tn,ite_true,Int.mul_one,Int.add_zero,Nat.zero_add,
      show 1/2=0 by decide]
    rw [tswap]
    apply td
    intro y _
    exact innerPick p B i j s X hx y.1 y.2
  · rw [Nat.add_zero,Int.pow_add]
    apply td
    intro x hx
    apply td
    intro y _
    have w := wBound p B x.1 y.1
    rw [(sel_prop hx).2] at w
    exact Int.mul_dvd_mul w (pp_dvd p B i j s x.2 y.2)

/-! The leading contribution from a square product of the odd blocks.
Two nonconstant colors force both normalized permanents to be even.
One such color has a multiplicity equal to the number of slots. -/

private def deep (p : Params) (fs : List Vec) :=
  okay p fs ∧ flat p.k (wf fs) ∧ wf fs 0%2=0

private theorem deepNext (p : Params) (f : Vec) (fs : List Vec) (hf : good p.k f)
    (h : deep p fs) : deep p (f::fs) := by
  refine ⟨gCons hf h.1,flTimes p hf h.2.1 h.2.2,?_⟩
  change f 0 * wf fs 0 %2=0
  rw [Int.mul_emod,h.2.2]; simp

private theorem deepNew (p : Params) (f : Vec) (fs : List Vec) (hf : good p.k f)
    (h : okay p fs) (ef : f 0%2=0) (es : wf fs 0%2=0) : deep p (f::fs) := by
  refine ⟨gCons hf h,pairFlat p hf (wfV _ _ _ h) ef es,?_⟩
  change f 0 * wf fs 0 %2=0
  rw [Int.mul_emod,ef]; simp

private theorem bDeep (p : Params) (B : Kernel p.k p.a) (s : Nat) (fs gs : List Vec)
    (hf : deep p fs) (hg : deep p gs) :
    (2:Int)^(2*p.A) ∣ bridge B.colors (os p) (os p) s fs gs := by
  induction s generalizing fs gs with
  | zero =>
    rw [bridge,show 2*p.A=p.A+p.A by omega,Int.pow_add]
    exact Int.mul_dvd_mul (pv_extra p _ hf.1 hf.2.1 hf.2.2) (pv_extra p _ hg.1 hg.2.1 hg.2.2)
  | succ s ih =>
    rw [bridge]; apply td; intro c hc
    have t := gColor p B c hc
    exact ih _ _ (deepNext p _ _ t.1 hf) (deepNext p _ _ t.2 hg)

private def leadF (p : Params) (B : Kernel p.k p.a) (u : Nat) := -B.D*oz u
private theorem leadGood (p : Params) (B : Kernel p.k p.a) : good p.k (leadF p B) :=
  varProd _ _ _ _ (by intro a j _; simp) (good_oz p)

private def bMain (p : Params) (B : Kernel p.k p.a) (s : Nat) (fs gs : List Vec) :=
  pv (List.replicate s (leadF p B)++fs) (os p) * pv (List.replicate s oz++gs) (os p)

private theorem bMain_succ (p : Params) (B : Kernel p.k p.a) (s : Nat) (fs gs : List Vec) :
    bMain p B (s+1) fs gs = bMain p B s (leadF p B::fs) (oz::gs) := by
  simp only [bMain,List.replicate_succ',List.append_assoc,List.cons_append,List.nil_append]

private theorem bMarked (p : Params) (B : Kernel p.k p.a) (s : Nat) (fs gs : List Vec)
    (hf : okay p fs) (hg : okay p gs) (ef : wf fs 0%2=0) (eg : wf gs 0%2=0) :
    (2:Int)^(2*p.A) ∣ bridge B.colors (os p) (os p) s fs gs - bMain p B s fs gs := by
  induction s generalizing fs gs with
  | zero => simp [bridge,bMain]
  | succ s ih =>
    have l (f : Vec) (xs : List Vec) (e : wf xs 0%2=0) : wf (f::xs) 0%2=0 := by
      change f 0*wf xs 0%2=0
      rw [Int.mul_emod,e]; simp
    have w := ih _ _ (gCons (leadGood p B) hf) (gCons (good_oz p) hg)
      (l _ _ ef) (l _ _ eg)
    rw [bridge,bMain_succ]
    change _ ∣ bridge B.colors _ _ s (leadF p B::fs) (oz::gs) +
      tot B.cs (fun c => bridge B.colors _ _ s (c.1::fs) (c.2::gs)) - _
    rw [show ∀ x y z : Int, x+y-z=x-z+y by intros; omega]
    apply Int.dvd_add w
    apply td; intro c hc
    obtain ⟨x,y,a,b⟩ := B.valid c hc
    exact bDeep p B s _ _ (deepNew p _ _ x hf a ef) (deepNew p _ _ y hg b eg)

private def bOne (p : Params) (B : Kernel p.k p.a) (s : Nat) (fs gs : List Vec) :=
  tot B.cs (fun c => bMain p B s (c.1::fs) (c.2::gs))

private theorem bOne_succ (p : Params) (B : Kernel p.k p.a) (s : Nat) (fs gs : List Vec) :
    bOne p B (s+1) fs gs = bOne p B s (leadF p B::fs) (oz::gs) := by
  apply te; intro c _
  rw [bMain_succ]
  unfold bMain pv
  rw [pe_perm _ ((List.Perm.swap _ _ fs).append_left _),
    pe_perm _ ((List.Perm.swap _ _ gs).append_left _)]

private theorem bOne_dvd (p : Params) (B : Kernel p.k p.a) (s : Nat) (fs gs : List Vec)
    (hf : okay p fs) (hg : okay p gs) : (2:Int)^(2*(p.A-1)) ∣ bOne p B s fs gs := by
  unfold bOne
  apply td
  intro c hc
  have v := B.valid c hc
  rw [show 2*(p.A-1)=(p.A-1)+(p.A-1) by omega,Int.pow_add]
  exact Int.mul_dvd_mul (pv_dvd p _ (gAppend (gRep (leadGood p B) s) (gCons v.1 hf)))
    (pv_dvd p _ (gAppend (gRep (good_oz p) s) (gCons v.2.1 hg)))

private theorem bUnmarked (p : Params) (B : Kernel p.k p.a) (s : Nat) (fs gs : List Vec)
    (hf : okay p fs) (hg : okay p gs) :
    (2:Int)^(2*p.A) ∣ bridge B.colors (os p) (os p) s fs gs - bMain p B s fs gs -
      s*bOne p B (s-1) fs gs := by
  induction s generalizing fs gs with
  | zero => simp [bridge,bMain]
  | succ s ih =>
    have w := ih _ _ (gCons (leadGood p B) hf) (gCons (good_oz p) hg)
    have u : (2:Int)^(2*p.A) ∣
        tot B.cs (fun c => bridge B.colors (os p) (os p) s (c.1::fs) (c.2::gs)) -
          bOne p B s fs gs := by
      have sub {α : Type} (l : List α) (f g : α → Int) :
          tot l f - tot l g = tot l (fun x => f x - g x) := by
        induction l with
        | nil => rfl
        | cons x l ih => rw [tc,tc,tc,←ih]; omega
      rw [bOne,sub]; apply td; intro c hc
      obtain ⟨x,y,a,b⟩ := B.valid c hc
      apply bMarked p B s _ _ (gCons x hf) (gCons y hg)
      · change c.1 0*wf fs 0%2=0
        rw [Int.mul_emod,a]; simp
      · change c.2 0*wf gs 0%2=0
        rw [Int.mul_emod,b]; simp
    have v : (s:Int)*bOne p B (s-1) (leadF p B::fs) (oz::gs) = s*bOne p B s fs gs := by
      cases s with
      | zero => simp
      | succ t => rw [Nat.add_sub_cancel,←bOne_succ]
    rw [v] at w
    obtain ⟨t,ht⟩ := Int.dvd_add w u
    rw [bridge,bMain_succ,Nat.add_sub_cancel, Int.natCast_succ]
    change _ ∣ bridge B.colors (os p) (os p) s (leadF p B::fs) (oz::gs) +
      tot B.cs (fun c => bridge B.colors (os p) (os p) s (c.1::fs) (c.2::gs)) - _ - _
    exact ⟨t,by rw [←ht]; grind only⟩

private theorem pv_scaled (p : Params) (B : Kernel p.k p.a) (q : Nat) (fs : List Vec)
    (us : List Nat) :
    pv (List.replicate q (leadF p B)++fs) us = (-B.D)^q * pv (List.replicate q oz++fs) us := by
  unfold pv
  induction q generalizing us with
  | zero => simp
  | succ q ih =>
    rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append,
      Pe,Pe,←tl, Int.pow_succ]
    apply te; intro x _
    rw [ih]; unfold leadF; grind only

theorem mid_diag (p : Params) (B : Kernel p.k p.a) (q : Nat) (X Y : List Tag)
    (hq : p.lead q) (_hX : q+X.length=p.A) (_hY : q+Y.length=p.A) :
    (2:Int)^(2*(p.A-1)+2) ∣ mid p B 0 0 q 0 X Y - (-B.D)^q * diagP p B q X * diagP p B q Y := by
  have h := bUnmarked p B q _ _ (mapGood p B Y) (mapGood p B X)
  have m : (2:Int)^(2*p.A) ∣ q * bOne p B (q-1) (Y.map B.F) (X.map B.F) := by
    rw [show 2*p.A=2+2*(p.A-1) by have := mPos p; omega, Int.pow_add]
    exact Int.mul_dvd_mul (Int.natCast_dvd_natCast.mpr (lead_four p q hq))
      (bOne_dvd p B _ _ _ (mapGood p B Y) (mapGood p B X))
  have v := Int.dvd_add h m
  rw [Int.sub_add_cancel,bMain,pv_scaled] at v
  rw [show 2*(p.A-1)+2=2*p.A by have := mPos p; omega]
  simp only [mid,select0,tc,tn,Pe,ite_true,Int.one_mul,Int.add_zero,productP,slots,
    List.replicate_zero,List.nil_append,diagP]
  rw [Int.mul_right_comm ((-B.D)^q)]
  exact v

end Krawtchouk.Odd.Family

namespace Krawtchouk.Odd.Family
open Krawtchouk.More
open scoped Classical
set_option maxHeartbeats 3000000

/-! ## From the original permanent to the two expansions -/

namespace Outer

private theorem pick_erase (l : List Nat) (h : l.Nodup) (g : Nat × List Nat → Int) :
    tot (pick l) g = tot l (fun i => g (i,l.erase i)) := by
  induction l generalizing g with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp h
    rw [pick,tc,tm,ih d,tc,List.erase_cons_head]
    congr 1
    apply te
    intro i hi
    have ne : a ≠ i := by intro e; apply n; rwa [e]
    rw [List.erase_cons_tail (by simp [ne])]

private theorem as_perm (M : Mat) (r c : List Nat) (h : r.Nodup) (e : r.length=c.length) :
    Pe M r c = permOn M r c := by
  rw [pe_flip]
  induction c generalizing r with
  | nil =>
    have emp : r = [] := List.eq_nil_of_length_eq_zero e
    simp [emp,Pe,permOn]
  | cons j c ih =>
    rw [Pe,pick_erase _ h,permOn]
    apply te
    intro i hi
    rw [ih _ (h.erase _) (by rw [List.length_erase_of_mem hi,e];simp)]

private theorem scale (M : Mat) (r c : List Nat) (d : Nat → Int) :
    Pe (fun i j => d i * M i j) r c = (r.map d).prod * Pe M r c := by
  induction r generalizing c with
  | nil => simp [Pe]
  | cons i r ih =>
    rw [Pe,Pe,List.map_cons,List.prod_cons,←tl]
    apply te
    intro z _
    rw [ih]
    grind only

private theorem const_prod (r : List Nat) (d : Int) :
    (r.map (fun _ => d)).prod = d^r.length := by
  induction r with
  | nil => simp
  | cons i r ih => rw [List.map_cons,List.prod_cons,ih,List.length_cons,Int.pow_succ,Int.mul_comm]

private theorem scale_raw (p : Params) (B : Kernel p.k p.a) (hB : B.Rep) :
    B.c^(p.N+1) * perm (p.N+1) (K p.N) =
      (((List.range (p.N+1)).map (fun i => (binom p.N i:Int))).prod) *
        Pe B.raw (List.range (p.N+1)) (List.range (p.N+1)) := by
  let r := List.range (p.N+1)
  have h : Pe (fun i j => B.c * K p.N i j) r r =
      Pe (fun i j => (binom p.N i:Int) * B.raw i j) r r := by
    apply pe_eq
    intro i hi j hj
    exact hB i j (Nat.le_of_lt_succ (List.mem_range.mp hi))
      (Nat.le_of_lt_succ (List.mem_range.mp hj))
  rw [scale (K p.N) _ _ (fun _ => B.c),const_prod,scale B.raw,
    as_perm _ _ _ List.nodup_range rfl] at h
  simpa only [r,List.length_range,perm] using h

private def lin (x : Vtx) (g : Vtx → Int) := match x with
| .raw i => g .C + (2*i:Int) * g (.E (.base i))
| _ => g x

private def wide {k a : Nat} (B : Kernel k a) (x y : Vtx) :=
  lin x (fun z => lin y (clean B z))

private theorem wide_col {k a : Nat} (B : Kernel k a) (x y : Vtx) :
    wide B x y = lin y (fun z => lin x (fun t => clean B t z)) := by
  cases x <;> cases y <;> simp only [wide,lin] <;> grind only

private theorem wide_dr {k a : Nat} (B : Kernel k a) (j : Nat) (y : Vtx) :
    wide B (.E (.base (2^(a-1)*j))) y =
      wide B (.E (.base 0)) y + 2^(a-1) * wide B (.E (.delta j)) y := by
  cases y <;> simp only [wide,lin,clean,B.Wdiff,B.Fdiff] <;> grind only

private theorem wide_dc {k a : Nat} (B : Kernel k a) (j : Nat) (x : Vtx) :
    wide B x (.E (.base (2^(a-1)*j))) =
      wide B x (.E (.base 0)) + 2^(a-1) * wide B x (.E (.delta j)) := by
  have col (x : Tag) : B.W x (.base (2^(a-1)*j)) =
      B.W x (.base 0) + 2^(a-1) * B.W x (.delta j) := by
    rw [B.Wsym,B.Wdiff,B.Wsym (.base 0),B.Wsym (.delta j)]
  cases x <;> simp only [wide,lin,clean,col,B.Fdiff] <;> grind only

private theorem ml_row (p : Params) (B : Kernel p.k p.a) (l : List Vtx) :
    Multilin p (fun xs => Pe (wide B) (xs++lab p) l) := by
  refine ⟨fun _ _ h => pe_perm _ (h.append_right _) _,?_,?_⟩
  · intro i xs
    exact pe_linear (M:=wide B) (x:=.raw i) (y:=.C) (z:=.E (.base i)) _
      (fun _ => rfl) (xs++lab p) l
  · intro j xs
    exact pe_linear _ (wide_dr B j) (xs++lab p) l

private theorem ml_col (p : Params) (B : Kernel p.k p.a) (l : List Vtx) :
    Multilin p (fun xs => Pe (wide B) l (xs++lab p)) := by
  refine ⟨fun _ _ h => pe_cp _ _ (h.append_right _),?_,?_⟩
  · intro i xs
    simp only [List.cons_append,pe_flip (wide B)]
    apply pe_linear
    intro v
    rw [wide_col,wide_col B v .C,wide_col B v (.E (.base i))]
    rfl
  · intro j xs
    simp only [List.cons_append,pe_flip (wide B)]
    exact pe_linear _ (fun v => wide_dc B j v) (xs++lab p) l

private def isClean : Vtx → Prop
| .raw _ => False
| _ => True

private theorem clean_side (p : Params) (x : Term) : ∀ v ∈ x.vs ++ lab p, isClean v := by
  intro v hv
  rcases List.mem_append.mp hv with hv|hv
  · rcases List.mem_append.mp hv with hv|hv
    · rw [(List.mem_replicate.mp hv).2];trivial
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      trivial
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    trivial

private theorem restrict (p : Params) (B : Kernel p.k p.a) (x y : Term) :
    Pe (wide B) (x.vs ++ lab p) (y.vs ++ lab p) =
      Pe (clean B) (x.vs ++ lab p) (y.vs ++ lab p) := by
  apply pe_eq
  intro u hu v hv
  have a := clean_side _ _ _ hu
  have b := clean_side _ _ _ hv
  cases u <;> cases v <;> first | contradiction | rfl

private def label (i : Nat) : Vtx := if i%2=1 then .O (i/2) else .raw (i/2)

private theorem raw_eq {k a : Nat} (B : Kernel k a) (i j : Nat) :
    wide B (label i) (label j) = B.raw i j := by
  have e (i : Nat) (h : ¬i%2=1) : (2*((i:Int)/2))=i := by omega
  by_cases u : i%2=1 <;> by_cases v : j%2=1
  · simp [label,u,v,wide,lin,clean,Kernel.raw,Kernel.colors,dot]
  · simp [label,u,v,wide,lin,clean,Kernel.raw,e j v]
  · simp [label,u,v,wide,lin,clean,Kernel.raw,e i u]
  · simp [label,u,v,wide,lin,clean,Kernel.raw,e i u,e j v]
    grind only

private theorem labels (n : Nat) : ((List.range (2*n+1)).map label).Perm
    (((List.range (n+1)).map Vtx.raw) ++ ((List.range n).map Vtx.O)) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have odd : label (2*n+1) = .O n := by
      rw [label,ite_eq_left (by omega),show (2*n+1)/2=n by omega]
    have even : label (2*n+1+1) = .raw (n+1) := by
      rw [label,ite_eq_right (by omega),show (2*n+1+1)/2=n+1 by omega]
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega,List.range_succ (n:=2*n+1+1),
      List.range_succ (n:=2*n+1),List.range_succ (n:=n+1)]
    simp only [List.map_append,List.map_cons,List.map_nil,odd,even]
    apply ((ih.append_right [.O n]).append_right [.raw (n+1)]).trans
    rw [List.append_assoc,List.append_assoc,List.append_assoc]
    apply List.Perm.append_left
    rw [List.range_succ,List.map_append,List.map_cons,List.map_nil]
    rw [←List.append_assoc]
    exact List.perm_append_comm

private theorem raw_wide (p : Params) (B : Kernel p.k p.a) :
    Pe B.raw (List.range (p.N+1)) (List.range (p.N+1)) =
      Pe (wide B) (sides p ++ lab p) (sides p ++ lab p) := by
  have a := p.ha
  have h : p.N=2*p.A := by
    unfold Params.N Params.A Params.k
    rw [Nat.mul_comm 2 (2^_),←Nat.pow_succ,show (2*p.a+p.b-1).succ=2*p.a+p.b by omega]
  unfold sides lab os
  rw [h,←pe_perm (wide B) (labels p.A),←pe_cp (wide B) _ (labels p.A),pe_map,pe_cm]
  exact pe_eq (fun i _ j _ => (raw_eq B i j).symm)

end Outer

/-- Expand the two sets of even labels after extracting the row binomial factors. -/
theorem outer (p : Params) (B : Kernel p.k p.a) (hB : B.Rep) (ts : List Term)
    (expansion : ∀ f, Multilin p f →
      f (sides p) = (ts.map (fun x => x.w * f x.vs)).sum) :
    B.c^(p.N+1) * perm (p.N+1) (K p.N) =
      (((List.range (p.N+1)).map (fun i => (binom p.N i:Int))).prod) *
        tot ts (fun x => tot ts (fun y => weightedPermanent p B x y)) := by
  rw [Outer.scale_raw p B hB,Outer.raw_wide]
  congr 1
  apply (expansion _ (Outer.ml_row p B (sides p ++ lab p))).trans
  apply te
  intro x _
  have eq := expansion _ (Outer.ml_col p B (x.vs ++ lab p))
  change Pe _ _ _ = tot ts _ at eq
  rw [eq,←tl]
  apply te
  intro y _
  rw [Outer.restrict,weightedPermanent,Int.mul_assoc]

end Krawtchouk.Odd.Family

namespace Krawtchouk.Odd.Family
open Krawtchouk.More
open scoped Classical
set_option maxHeartbeats 3000000

/-! ## Evaluation of the surviving diagonal terms -/

private def epSide (p : Params) (B : Kernel p.k p.a) (q : Nat) (x : Term) : Int :=
  if x.m=q then x.w * diagP p B q x.xs else 0

private def epCoeff (p : Params) (B : Kernel p.k p.a) (q : Nat) : Int :=
  ((q:Int)+1)*B.c^(q+1)*(-B.D)^q

private def epPair (p : Params) (B : Kernel p.k p.a) (q : Nat) (x y : Term) : Int :=
  epCoeff p B q * epSide p B q x * epSide p B q y

private def epTerm (p : Params) (B : Kernel p.k p.a) (q : Nat) (ts : List Term) : Int :=
  epCoeff p B q * (tot ts (epSide p B q))^2

private theorem epSum (p : Params) (B : Kernel p.k p.a) (q : Nat) (ts : List Term) :
    tot ts (fun x => tot ts (fun y => epPair p B q x y)) = epTerm p B q ts := by
  simp only [epPair, epTerm, tl, tr]
  grind only

private theorem epSplit (p : Params) (B : Kernel p.k p.a) (x y : Term) :
    mainContribution p B x y =
      epPair p B p.Q x y + (if p.b=0 then 0 else epPair p B p.L x y) := by
  have hb := p.hb
  have hq : 4 ≤ p.Q := Nat.pow_le_pow_right (by decide : 0 < 2) p.ha
  by_cases h : p.b=0
  · have hl : p.L=p.Q := by rw [Params.L,h,Nat.add_zero]; rfl
    simp only [mainContribution,Params.lead,hl,or_self,h,↓reduceIte,Int.add_zero,epPair,epCoeff,epSide]
    split <;> split <;> split <;> grind only
  · have hl : p.L=2*p.Q := by rw [Params.L,show p.b=1 by omega,Nat.pow_succ']; rfl
    have hn : p.Q ≠ p.L := by omega
    rw [ite_eq_right h]
    unfold epPair epCoeff epSide mainContribution Params.lead
    by_cases h1 : x.m = p.Q
    · rw [h1]
      simp only [hn,↓reduceIte,true_or,and_true,Int.mul_zero,Int.zero_mul,Int.add_zero]
      by_cases h2 : y.m = p.Q
      · rw [h2]
        simp only [↓reduceIte]
        grind only
      · simp only [Ne.symm h2, h2,↓reduceIte,Int.mul_zero]
    by_cases h1' : x.m = p.L
    · rw [h1']
      simp only [Ne.symm hn,↓reduceIte,or_true,and_true,Int.mul_zero,Int.zero_mul,Int.zero_add]
      by_cases h2 : y.m = p.L
      · rw [h2]
        simp only [↓reduceIte]
        grind only
      · simp only [Ne.symm h2, h2,↓reduceIte,Int.mul_zero]
    simp only [h1,h1',↓reduceIte,or_false,and_false,Int.mul_zero,Int.zero_mul,Int.zero_add]

private theorem epCollect (p : Params) (B : Kernel p.k p.a) (ts : List Term) :
    tot ts (fun x => tot ts (fun y => mainContribution p B x y)) =
    epTerm p B p.Q ts + (if p.b=0 then 0 else epTerm p B p.L ts) := by
  by_cases h : p.b=0
  · simp only [epSplit,h,↓reduceIte,Int.add_zero]
    exact epSum p B p.Q ts
  simp only [epSplit,h,↓reduceIte,tadd,epSum]

private theorem epProd {x y : Int} {a b : Nat} (hx : Exact x a) (hy : Exact y b) :
    Exact (x*y) (a+b) := by
  obtain ⟨s,hs⟩ := hx
  obtain ⟨t,ht⟩ := hy
  exact ⟨2*s*t+s+t,by rw [hs,ht,Int.pow_add];grind only⟩

private theorem epTail (p : Params) (B : Kernel p.k p.a) (q : Nat) (hq : p.lead q)
    (dg : ∀ q (X : List Tag), q+X.length=p.A → (2:Int)^(p.A-1) ∣ diagP p B q X)
    (x : Term) (hx : RemainderTerm p x ∨ x.m≠q) :
    (2:Int)^(p.baseExp q + (p.A-1) + 1) ∣ epSide p B q x := by
  by_cases h : x.m=q
  · have he := hx.resolve_right (fun hu => hu h)
    obtain ⟨z,hz⟩ := he.1.2.1
    have lt := he.2 (h.symm ▸ hq)
    rw [h] at lt
    obtain ⟨w,hw⟩ := dg q x.xs (h ▸ he.1.1)
    refine ⟨2^(x.e-p.baseExp q-1) * z * w,?_⟩
    rw [epSide,ite_eq_left h,hz,hw]
    have hh : p.baseExp q + (p.A-1) + 1 + (x.e-p.baseExp q-1)=x.e+(p.A-1) := by omega
    calc
      _ = (2:Int)^(x.e+(p.A-1)) * (z*w) := by rw [Int.pow_add];ac_rfl
      _ = _ := by rw [← hh,Int.pow_add];ac_rfl
  rw [epSide,ite_eq_right h]
  exact Int.dvd_zero _

private theorem epTrace (p : Params) (B : Kernel p.k p.a) (q : Nat) (hq : p.lead q)
    (dg : ∀ q (X : List Tag), q+X.length=p.A → (2:Int)^(p.A-1) ∣ diagP p B q X)
    (ex : ∀ q (X : List Tag), p.lead q → q+X.length=p.A → Normal X →
      Exact (diagP p B q X) (p.A-1))
    (u : Term) (us : List Term) (hu : LeadingTerm p q u)
    (hus : ∀ x ∈ us, RemainderTerm p x ∨ x.m≠q) :
    Exact (tot (u::us) (epSide p B q)) (p.baseExp q + (p.A-1)) := by
  have hv := hu.2.2.2.1
  rw [hu.2.2.1] at hv
  have hw := ex q u.xs hq (hu.2.1 ▸ hu.1.1) hu.2.2.2.2
  obtain ⟨z,hz⟩ := epProd hv hw
  obtain ⟨w,fw⟩ := td (l:=us) (f:=epSide p B q)
    (fun x h => epTail p B q hq dg x (hus x h))
  rw [tc,fw,epSide,ite_eq_left hu.2.1,hz,Int.pow_succ]
  exact ⟨z+w,by grind only⟩

private theorem epTraceDisplay (p : Params) (B : Kernel p.k p.a) (ts : List Term)
    (h : Expansion p ts)
    (dg : ∀ q (X : List Tag), q+X.length=p.A → (2:Int)^(p.A-1) ∣ diagP p B q X)
    (ex : ∀ q (X : List Tag), p.lead q → q+X.length=p.A → Normal X →
      Exact (diagP p B q X) (p.A-1))
    (q : Nat) (hq : p.lead q) :
    Exact (tot ts (epSide p B q)) (p.baseExp q + (p.A-1)) := by
  obtain ⟨u,v,tail,hu,hv,rfl,ht⟩ := h
  by_cases hb : p.b=0
  · have hl : p.L=p.Q := by rw [Params.L,hb,Nat.add_zero];rfl
    have hq' : q=p.Q := hq.elim id (fun f => f.trans hl)
    rw [ite_eq_left hb,hq']
    exact epTrace p B p.Q (Or.inl rfl) dg ex u tail hu (fun x hx => Or.inl (ht x hx))
  have h1 := p.hb
  have hl : p.L=2*p.Q := by rw [Params.L,show p.b=1 by omega,Nat.pow_succ'];rfl
  have hq0 : 4 ≤ p.Q := Nat.pow_le_pow_right (by decide : 0 < 2) p.ha
  rw [ite_eq_right hb]
  rcases hq with rfl|rfl
  · apply epTrace p B p.Q (Or.inl rfl) dg ex u (v::tail) hu
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · have := hv.2.1
      exact Or.inr (by omega)
    · exact Or.inl (ht x h)
  · have hs : tot (u::v::tail) (epSide p B p.L) = tot (v::u::tail) (epSide p B p.L) := by
      simp only [tc]
      grind only
    rw [hs]
    apply epTrace p B p.L (Or.inr rfl) dg ex v (u::tail) hv
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · have := hu.2.1
      exact Or.inr (by omega)
    · exact Or.inl (ht x h)

private theorem epOddMul {x y : Int} (hx : x%2=1) (hy : y%2=1) : (x*y)%2=1 := by
  rw [Int.mul_emod,hx,hy]
  decide

private theorem epOddPow {x : Int} (hx : x%2=1) (q : Nat) : (x^q)%2=1 := by
  induction q with
  | zero => rw [Int.pow_zero]; decide
  | succ q ih =>
    rw [Int.pow_succ]
    exact epOddMul ih hx

private theorem epFour (p : Params) : (4:Int) ∣ (p.Q:Int) :=
  Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 p.ha)

private theorem epNormalize (p : Params) (B : Kernel p.k p.a) (ts : List Term)
    (q : Nat) (hq : p.lead q)
    (exp : p.S = 2*p.baseExp q + (p.k-1)*(q+1) + 2*(p.A-1))
    (trace : Exact (tot ts (epSide p B q)) (p.baseExp q + (p.A-1))) :
    ∃ z : Int, z%2=1 ∧ epTerm p B q ts = 2^p.S * (B.D * (((q:Int)+1)*z^2)) := by
  obtain ⟨w,hw⟩ := trace
  have even : q%2=0 := by
    have hb := p.hb
    have h4 := epFour p
    rcases hq with rfl|rfl
    · omega
    · rcases (show p.b=0 ∨ p.b=1 by omega) with h|h
      · rw [show p.L=p.Q by rw [Params.L,h,Nat.add_zero]; rfl]; omega
      · rw [show p.L=2*p.Q by rw [Params.L,h,Nat.pow_succ']; rfl]; omega
  refine ⟨B.D^q*(2*w+1),epOddMul (epOddPow B.odd q) (by omega),?_⟩
  have hS : p.S=(p.k-1)*(q+1)+(p.baseExp q+(p.A-1))*2 := by omega
  rw [epTerm,epCoeff,hw,Kernel.c,Int.mul_pow,Int.neg_pow,even,Int.pow_zero,Int.one_mul,
      Int.pow_succ B.D,hS,Int.pow_add 2 ((p.k-1)*(q+1)),Int.pow_mul,Int.pow_mul]
  grind only

/-- The diagonal factors recombine as squares. In the odd case both
indices are multiples of four, and the two odd squares add to exactly
twice an odd integer after the common factor is removed. -/
theorem endpoints (p : Params) (B : Kernel p.k p.a) (ts : List Term) (h : Expansion p ts)
    (exp : ∀ m, p.lead m → p.S = 2*p.baseExp m + (p.k-1)*(m+1) + 2*(p.A-1))
    (dg : ∀ q (X : List Tag), q+X.length=p.A → (2:Int)^(p.A-1) ∣ diagP p B q X)
    (ex : ∀ q (X : List Tag), p.lead q → q+X.length=p.A → Normal X →
      Exact (diagP p B q X) (p.A-1)) :
    Exact (tot ts (fun x => tot ts (fun y => mainContribution p B x y))) p.T := by
  have hu : p.lead p.Q := Or.inl rfl
  obtain ⟨x,hx,he⟩ := epNormalize p B ts p.Q hu (exp _ hu) (epTraceDisplay p B ts h dg ex _ hu)
  rw [epCollect,he,Params.T]
  by_cases hb : p.b=0
  · rw [ite_eq_left hb,Int.add_zero,hb,Nat.add_zero]
    have hq : ((p.Q:Int)+1)%2=1 := by have := epFour p; omega
    have ho := epOddMul B.odd (epOddMul hq (epOddPow hx 2))
    refine ⟨(B.D * (((p.Q:Int)+1)*x^2))/2,?_⟩
    congr 1
    omega
  have hv : p.lead p.L := Or.inr rfl
  obtain ⟨y,hy,he'⟩ := epNormalize p B ts p.L hv (exp _ hv) (epTraceDisplay p B ts h dg ex _ hv)
  have h1 : p.b=1 := by have := p.hb; omega
  have hl : p.L=2*p.Q := by rw [Params.L,h1,Nat.pow_succ'];rfl
  obtain ⟨z,hz⟩ := two_endpoints p.Q x y B.D 0 (epFour p) hx hy B.odd
  refine ⟨z,?_⟩
  rw [ite_eq_right hb,he',hl,Int.natCast_mul,show ((2:Nat):Int)=2 by rfl,h1,Int.pow_succ]
  rw [Int.pow_one,Int.mul_zero,Int.add_zero] at hz
  have hh := congrArg (fun t => (2:Int)^p.S * t) hz
  grind only

end Krawtchouk.Odd.Family

namespace Krawtchouk.Odd.Family
open Krawtchouk.More
open scoped Classical
set_option maxHeartbeats 3000000

/-! ## Summation of congruences and cancellation of the normalization -/

private theorem can_regular (p : Params) (ts : List Term) (dis : Expansion p ts)
    (x : Term) (hx : x ∈ ts) : AdmissibleTerm p x := by
  obtain ⟨u,v,t,hu,hv,rfl,ht⟩ := dis
  rcases List.mem_cons.mp hx with h|h
  · subst h
    exact ⟨hu.1,fun _ => Or.inr hu.2.2.2.2⟩
  have hh : x=v ∨ x∈t := by
    split at h
    · exact Or.inr h
    · exact List.mem_cons.mp h
  rcases hh with he|he
  · subst he
    exact ⟨hv.1,fun _ => Or.inr hv.2.2.2.2⟩
  have e := ht x he
  exact ⟨e.1,fun l => Or.inl (e.2 l)⟩

private theorem can_sub (ts : List Term) (f g : Term → Int) :
    tot ts (fun x => f x-g x) = tot ts f - tot ts g := by
  induction ts with
  | nil => simp
  | cons x xs ih => rw [tc,tc,tc,ih];grind only

theorem sum_congruent (p : Params) (B : Kernel p.k p.a) (ts : List Term) (dis : Expansion p ts)
    (ep : Exact (tot ts (fun x => tot ts (fun y => mainContribution p B x y))) p.T)
    (con : ∀ x y, AdmissibleTerm p x → AdmissibleTerm p y →
      (2:Int)^(p.T+1) ∣ weightedPermanent p B x y - mainContribution p B x y) :
    Exact (tot ts (fun x => tot ts (fun y => weightedPermanent p B x y))) p.T := by
  have h : (2:Int)^(p.T+1) ∣
      tot ts (fun x => tot ts (fun y => weightedPermanent p B x y - mainContribution p B x y)) := by
    apply td
    intro x hx
    apply td
    intro y hy
    exact con x y (can_regular p ts dis x hx) (can_regular p ts dis y hy)
  simp only [can_sub] at h
  obtain ⟨z,hz⟩ := ep
  obtain ⟨w,hw⟩ := h
  rw [hz,Int.pow_succ] at hw
  exact ⟨z+w,by grind only⟩

theorem finish (p : Params) (B : Kernel p.k p.a) (z : Int) (hz : Exact z p.T)
    (he : B.c^(p.N+1) * perm (p.N+1) (K p.N) =
      (((List.range (p.N+1)).map (fun i => (binom p.N i:Int))).prod) * z)
    (hbin : Exact (((List.range (p.N+1)).map (fun i => (binom p.N i:Int))).prod)
      ((p.k-1)*p.N+1))
    (hs : (p.k-1)*(p.N+1) + oddExponent p.k = ((p.k-1)*p.N+1) + p.T) :
    Exact (perm (p.N+1) (K p.N)) (oddExponent p.k) := by
  have hodd (n : Nat) : (B.D^n)%2=1 := by
    induction n with
    | zero => rw [Int.pow_zero];decide
    | succ n ih => rw [Int.pow_succ,Int.mul_emod,B.odd,ih];decide
  obtain ⟨v,hv⟩ := hbin
  obtain ⟨w,hw⟩ := hz
  apply num_odd_cancel _ (hodd (p.N+1))
  refine ⟨2*v*w+v+w, Int.eq_of_mul_eq_mul_left
    (show (2:Int)^((p.k-1)*(p.N+1)) ≠ 0 from Int.pow_ne_zero (by decide)) ?_⟩
  rw [Kernel.c, Int.mul_pow, ← Int.pow_mul, hv,hw] at he
  calc
    _ = (B.D^(p.N+1) * 2^((p.k-1)*(p.N+1))) * perm (p.N+1) (K p.N) := by ac_rfl
    _ = (2:Int)^(((p.k-1)*p.N+1)+p.T) * (2*(2*v*w+v+w)+1) := by
      rw [he,Int.pow_add 2 ((p.k-1)*p.N+1)]
      grind only
    _ = _ := by rw [← hs, Int.pow_add,Int.mul_assoc]

end Krawtchouk.Odd.Family

namespace Krawtchouk.Odd.Family
open Krawtchouk.More
open scoped Classical
set_option maxHeartbeats 3000000

/-! ## Recovering the valuation of the permanent

The labeled slots overcount by i! j! s!. We keep the identity integral
and cancel these factors only after the full power of two is accounted for.
-/

private theorem dp {a b : Nat} {x y : Int} (h : (2:Int)^a ∣ x) (g : (2:Int)^b ∣ y) :
    (2:Int)^(a+b) ∣ x*y := by rw [Int.pow_add]; exact Int.mul_dvd_mul h g

private theorem dp_le {a b : Nat} {x : Int} (h : a ≤ b) (e : (2:Int)^b ∣ x) :
    (2:Int)^a ∣ x := by
  apply Int.dvd_trans _ e
  rw [show b=a+(b-a) by omega,Int.pow_add]
  exact Int.dvd_mul_right _ _

private theorem from_exact {x : Int} {n : Nat} (e : Exact x n) : (2:Int)^n ∣ x := by
  obtain ⟨w,h⟩ := e; exact ⟨_,h⟩

private theorem cancelOdd (m : Nat) (x z : Int)
    (h : (2:Int)^m ∣ (2*z+1)*x) : (2:Int)^m ∣ x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    obtain ⟨y,hy⟩ := h
    rw [Int.pow_succ,Int.mul_right_comm] at hy
    have hx : x = 2 * (x/2) := by
      rw [Int.add_mul,Int.one_mul,Int.mul_assoc] at hy
      omega
    have hx' : (2*z+1)*(x/2) = 2^m*y := by
      calc
        _ = (2*z+1)*x - (2*z+1)*(x/2) := by grind only
        _ = _ := by grind only
    obtain ⟨w,hw⟩ := ih (x/2) ⟨y,hx'⟩
    exact ⟨w,by rw [Int.pow_succ]; grind only⟩

private theorem dp_cancel (x y : Int) (m n : Nat) (hx : Exact x m)
    (h : (2:Int)^(n+m) ∣ x*y) : (2:Int)^n ∣ y := by
  obtain ⟨z,hz⟩ := hx
  rw [hz,Int.mul_assoc,Nat.add_comm,Int.pow_add] at h
  exact cancelOdd n y z (Int.dvd_of_mul_dvd_mul_left (Int.pow_ne_zero (by decide)) h)

private theorem capPow (p : Params) (B : Kernel p.k p.a) (n : Nat) :
    (2:Int)^((p.k-1)*n) ∣ B.c^n := by
  rw [Kernel.c,Int.mul_pow,Int.pow_mul]
  exact Int.dvd_mul_left _ _

theorem layer_drop (p : Params) (B : Kernel p.k p.a) (x y : Term) (i j l : Nat)
    (hx : AdmissibleTerm p x) (hy : AdmissibleTerm p y)
    (e : ¬ (x.m=y.m ∧ p.lead x.m ∧ i=0 ∧ j=0 ∧ l=0)) :
    (2:Int)^(p.T+1) ∣ layer p B x y i j l := by
  by_cases h : x.m+i=y.m+j
  · by_cases hm : y.m+j+l < i+j
    · rw [layer_zero p B x y i j l hy.1 hm];exact Int.dvd_zero _
    let q := x.m+i
    let s := q+l-(i+j)
    have a : x.m+i=q := rfl
    have b : y.m+j=q := h.symm
    have c : i+j+s=q+l := by unfold s;omega
    have ne : ¬(p.lead q ∧ i=0 ∧ j=0 ∧ l=0) := by
      rintro ⟨hq,hi,hj,hl⟩
      exact e ⟨by omega,by rw [show x.m=q by omega];exact hq,hi,hj,hl⟩
    have bd := sep p x y q i j s l hx hy a b c ne
    apply dp_cancel _ _ _ _ (num_mul (num_mul (fac_exact i) (fac_exact j)) (fac_exact s))
    rw [layer_eq p B x y q i j s l hx.1 hy.1 a b c]
    have := hx.1.1
    have := hy.1.1
    have main := mid_dvd p B i j s l x.xs y.xs (by omega) (by omega)
    refine dp_le ?_ (dp (dp (dp (dp hx.1.2.1 hy.1.2.1)
      (dp (from_exact (fac_exact (q+1))) (capPow p B (q+1)))) (Int.dvd_refl _)) main)
    omega
  · simp [layer,caps,h]

private theorem end_lower (p : Params) (x : Term) (h : WeightBound p x) (hl : p.lead x.m) :
    p.baseExp x.m ≤ x.e := by
  obtain ⟨r,g,_,_,cost,_⟩ := h.2.2
  have le : x.m ≤ p.L := by
    rcases hl with hq|hq
    · rw [hq]; exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    · omega
  have n : p.N=p.Q*p.L := by
    rw [Params.N,Params.k,Params.Q,Params.L,←Nat.pow_add];congr 1;omega
  have lo := Nat.mul_le_mul_right p.L (show p.a+1 ≤ p.Q from Nat.lt_two_pow_self)
  rw [←n,Nat.succ_mul] at lo
  have := Nat.mul_le_mul_left p.a le
  rw [Params.baseExp,Params.H,Nat.succ_mul,Nat.mul_sub]
  omega

theorem layer_keep (p : Params) (B : Kernel p.k p.a) (x y : Term)
    (hx : AdmissibleTerm p x) (hy : AdmissibleTerm p y)
    (he : x.m=y.m) (hl : p.lead x.m) :
    (2:Int)^(p.T+1) ∣ layer p B x y 0 0 0 - mainContribution p B x y := by
  have u := end_lower p x hx.1 hl
  have v := end_lower p y hy.1 (he ▸ hl)
  rw [← he] at v
  have z := layer_eq p B x y x.m 0 0 x.m 0 hx.1 hy.1 rfl he.symm (by omega)
  simp only [facI,Int.one_mul,Int.pow_zero,Int.mul_one] at z
  have nf : facI x.m ≠ 0 := by
    obtain ⟨w,hw⟩ := fac_exact x.m
    rw [hw];exact Int.mul_ne_zero (Int.pow_ne_zero (by decide)) (by omega)
  have eq : layer p B x y 0 0 0 =
      x.w*y.w*((x.m+1:Int)*B.c^(x.m+1))*mid p B 0 0 x.m 0 x.xs y.xs := by
    apply Int.eq_of_mul_eq_mul_left nf
    rw [z];ac_rfl
  rw [eq,mainContribution,ite_eq_left ⟨he,hl⟩,←Int.mul_sub]
  have md := mid_diag p B x.m x.xs y.xs hl hx.1.1 (by rw [he]; exact hy.1.1)
  refine dp_le ?_ (dp (dp (dp hx.1.2.1 hy.1.2.1)
      (Int.dvd_mul_of_dvd_right (capPow p B (x.m+1)))) md)
  have := p.hb
  rw [Params.T,end_exp p x.m hl]
  omega

private theorem sumMod {α : Type} (l : List α) (d : Int) (f g : α → Int)
    (h : ∀ i ∈ l, d ∣ f i - g i) : d ∣ tot l f - tot l g := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    rw [tc,tc,show f i + tot l f - (g i+tot l g) = (f i-g i)+(tot l f - tot l g) by omega]
    exact Int.dvd_add a b

theorem term_congruence (p : Params) (B : Kernel p.k p.a) (x y : Term)
    (hx : AdmissibleTerm p x) (hy : AdmissibleTerm p y) :
    (2:Int)^(p.T+1) ∣ weightedPermanent p B x y - mainContribution p B x y := by
  rw [weighted_sum]
  let h (i j l : Nat) := if 0=i then if 0=j then if 0=l then mainContribution p B x y else 0 else 0 else 0
  have sum : (tot (List.range (p.A+1)) fun i => tot (List.range (p.A+1)) fun j =>
      tot (List.range (x.xs.length+1)) (h i j)) = mainContribution p B x y := by
    have z {α : Type} (l : List α) : tot l (fun _ => 0) = 0 := tz (by intros;rfl)
    have step (m : Nat) (g : Nat → Int) :
        (tot (List.range (m+1)) fun i => if 0=i then g i else 0)=g 0 :=
      tonce _ _ _ (by omega)
    have t (i j : Nat) :
        tot (List.range (x.xs.length+1)) (h i j) =
          if 0=i then if 0=j then mainContribution p B x y else 0 else 0 := by
      unfold h
      by_cases a : 0=i
      · subst i
        by_cases b : 0=j
        · subst j; simp only [ite_true];exact step _ (fun _ => mainContribution p B x y)
        · simp only [ite_true,b,ite_false,z]
      · simp only [a,ite_false,z]
    simp only [t]
    have t2 (i : Nat) :
        (tot (List.range (p.A+1)) fun j =>
          if 0=i then if 0=j then mainContribution p B x y else 0 else 0) =
          if 0=i then mainContribution p B x y else 0 := by
      by_cases a : 0=i
      · subst i; simp only [ite_true];exact step _ (fun _ => mainContribution p B x y)
      · simp only [a,ite_false,z]
    simp only [t2]
    exact step _ (fun _ => mainContribution p B x y)
  rw [←sum]
  apply sumMod;intro i _;apply sumMod;intro j _;apply sumMod;intro l _
  by_cases he : x.m=y.m ∧ p.lead x.m ∧ i=0 ∧ j=0 ∧ l=0
  · obtain ⟨hm,hl,rfl,rfl,rfl⟩ := he
    exact layer_keep p B x y hx hy hm hl
  · have e : h i j l = 0 := by
      unfold h mainContribution
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      exact False.elim (he ⟨by grind only,by grind only,by omega,by omega,by omega⟩)
    rw [e,Int.sub_zero]
    exact layer_drop p B x y i j l hx hy he

/-! ## Full family, including the two small exponents -/

theorem param_valuation (p : Params) :
    Exact (perm (p.N+1) (K p.N)) (oddExponent p.k) := by
  have h : 2*p.a ≤ p.k := by unfold Params.k; omega
  obtain ⟨B,hB⟩ := kernel_exists p.k p.a p.ha h
  obtain ⟨ts,ht,he⟩ := side_expansion p
  have ep := endpoints p B ts ht (end_exp p) (diag_dvd p B) (diag_exact p B)
  have full := sum_congruent p B ts ht ep (term_congruence p B)
  exact finish p B _ full (outer p B hB ts he)
    (binoms_exact p.k (by have := p.ha; omega)) (shift_exp p)

/-- Exact 2-adic valuation of A397445 at every odd order one above
a power of two, starting at order five. -/
theorem odd_family (k : Nat) (hk : 2 ≤ k) :
    Exact (perm (2^k+1) (K (2^k))) (oddExponent k) := by
  by_cases h : k < 4
  · exact small_valuation k hk (by omega)
  let p : Params := ⟨k/2,k%2,by omega,by omega⟩
  have e : p.k=k := by unfold Params.k; simp only [p]; omega
  have z := param_valuation p
  rw [Params.N,e] at z
  exact z

theorem odd_family_even (k : Nat) (hk : 2 ≤ k) (he : k%2=0) :
    Exact (perm (2^k+1) (K (2^k))) (3*2^k-3*2^(k/2)-1) := by
  simpa only [oddExponent,he,ite_true] using odd_family k hk

theorem odd_family_odd (k : Nat) (hk : 2 ≤ k) (ho : k%2=1) :
    Exact (perm (2^k+1) (K (2^k))) (3*2^k-4*2^(k/2)) := by
  simpa [oddExponent,ho] using odd_family k hk

theorem odd_family_nonzero (k : Nat) (hk : 2 ≤ k) :
    perm (2^k+1) (K (2^k)) ≠ 0 := by
  obtain ⟨z,hz⟩ := odd_family k hk
  rw [hz]
  exact Int.mul_ne_zero (Int.pow_ne_zero (by decide)) (by omega)

/-- The same valuation for the explicit sum over bijections with the
alternating binomial formula for each matrix entry. -/
theorem odd_family_direct (k : Nat) (hk : 2 ≤ k) :
    Exact (permDirect (2^k+1) (K_binom (2^k))) (oddExponent k) := by
  have e : K_binom (2^k) = K (2^k) := by
    funext i j
    exact (K_eq_binomSum _ _ _).symm
  rw [e,←perm_eq_permDirect]
  exact odd_family k hk

/-- Equivalent sharp divisibility statement. -/
theorem odd_family_sharp (k : Nat) (hk : 2 ≤ k) :
    (2:Int)^oddExponent k ∣ perm (2^k+1) (K (2^k)) ∧
    ¬ (2:Int)^(oddExponent k+1) ∣ perm (2^k+1) (K (2^k)) := by
  refine ⟨from_exact (odd_family k hk),?_⟩
  obtain ⟨w,e⟩ := odd_family k hk
  rw [e,Int.pow_succ]
  intro h
  have ht := Int.dvd_of_mul_dvd_mul_left (Int.pow_ne_zero (by decide)) h
  omega

theorem valuation33 : Exact (perm 33 (K 32)) 80 := odd_family 5 (by decide)

end Krawtchouk.Odd.Family

namespace Krawtchouk.Odd.Family

#print axioms kernel_exists
#print axioms side_expansion
#print axioms fac_exact
#print axioms binoms_exact
#print axioms end_exp
#print axioms shift_exp
#print axioms sep
#print axioms tn
#print axioms tc
#print axioms tm
#print axioms ta
#print axioms te
#print axioms tz
#print axioms td
#print axioms tadd
#print axioms tl
#print axioms tr
#print axioms tswap
#print axioms tconst
#print axioms pickProp
#print axioms pickLen
#print axioms cutProp
#print axioms cutLen
#print axioms pickCut
#print axioms pe_deg
#print axioms pe_both
#print axioms pe_flip
#print axioms cutZero
#print axioms pe_app
#print axioms pe_capp
#print axioms pe_perm
#print axioms pe_cp
#print axioms pe_map
#print axioms pe_cm
#print axioms pe_eq
#print axioms pe_zero
#print axioms pe_czero
#print axioms pe_linear
#print axioms pe_dist
#print axioms pe_add
#print axioms cutFix
#print axioms pe_split
#print axioms sel_prop
#print axioms pick_def
#print axioms picked
#print axioms pe_scale
#print axioms pe_const
#print axioms cutMap
#print axioms filtered
#print axioms restrictN
#print axioms tonce
#print axioms groupN
#print axioms sel_len
#print axioms summap_flat
#print axioms word_sum
#print axioms pe_slots
#print axioms bridge_front
#print axioms bridge_const
#print axioms extras_eq
#print axioms extras_factor
#print axioms extras_zero
#print axioms rest_split
#print axioms cap_eq
#print axioms const_split
#print axioms ordered_slots
#print axioms layer_eq
#print axioms layer_zero
#print axioms rest_group
#print axioms reorder
#print axioms weighted_sum
#print axioms diag_dvd
#print axioms diag_exact
#print axioms mid_dvd
#print axioms mid_diag
#print axioms outer
#print axioms endpoints
#print axioms sum_congruent
#print axioms finish
#print axioms layer_drop
#print axioms layer_keep
#print axioms term_congruence
#print axioms param_valuation
#print axioms odd_family
#print axioms odd_family_even
#print axioms odd_family_odd
#print axioms odd_family_nonzero
#print axioms odd_family_direct
#print axioms odd_family_sharp
#print axioms valuation33

end Krawtchouk.Odd.Family
