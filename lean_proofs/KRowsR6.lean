import KrawtchoukSlopeR6
namespace Krawtchouk.More
set_option maxHeartbeats 3000000

def Mid (b i : Nat) := b≤i ∧ i<2*b
instance (b i) : Decidable (Mid b i) := by unfold Mid;infer_instance
def U (b i j : Nat) : Int :=
 if i<3*b then if Mid b i then K (3*b-1) i j/2 else K (3*b-1) i j
 else 1+2*(i:Int)*j

theorem decEven (N i r : Nat) (hi : i≤N) (hr : r≤i)
 (ev : binom N i%2=0) (od : binom N r%2=1) : binom (N-r) (i-r)%2=0 := by
 have t := tripleBin N i r r hi (by omega) hr (by omega)
 rw [Nat.sub_self,show binom r r=1 by rw [asChoose,SRSTriangle.choose_self],
    Nat.mul_one,show binom (N-i) 0=1 by rw [binom],Nat.mul_one] at t
 have u := congrArg (·%2) t
 rw [Nat.mul_mod,Nat.mul_mod (binom N i),od,ev] at u
 omega

theorem after (N i : Nat) (hi : i≤N) (odd : (N+1)%2=1) (m : Nat)
 (e : binom (N+1) (i+1) = (m+1)*((binom (N+1) (i+1))/(m+1)))
 (a : binom (N+1) (i+1)/(m+1)%2=1)
 (d : binom N i = (m+1)*(binom N i/(m+1))) : binom N i/(m+1)%2=(i+1)%2 := by
 have t := (bn (N+1) (i+1) (by omega)).resolve_right (by omega)
 rw [Nat.add_sub_cancel,Nat.add_sub_cancel] at t
 have z : (N+1)*(binom N i/(m+1))=(binom (N+1) (i+1)/(m+1))*(i+1) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0<m+1 by omega)
  rw [Nat.mul_left_comm,←d,←Nat.mul_assoc,←e]; exact t
 have w := congrArg (·%2) z
 rw [Nat.mul_mod,Nat.mul_mod (binom (N+1) (i+1)/(m+1)),a,odd] at w;omega

def Nice (n : Nat) (f : Nat → Int) (i : Nat) :=
 ∃ g, Slope f g n ∧ f 0%2=1 ∧ g 0%2=(i:Int)%2

theorem row (h b : Nat) (e : b=2^h) (lb : 4≤b) (i : Nat) :
 Nice (3*b) (U b i) i := by
 by_cases hi : i<3*b
 · have tr := tripleRow h i (by rw [←e];exact hi)
   rw [←e] at tr
   have o : (3*b-1)%2=1 := by
    cases h with
    | zero => omega
    | succ h => rw [Nat.pow_succ] at e;omega
   by_cases mid : Mid b i
   · have mi := mid
     unfold Mid at mi
     rw [ite_eq_left mi] at tr
     have ev (r : Nat) (l : r≤3) : binom (3*b-1-r) (i-r)%2=0 := by
      have t := tripleRow h r (by rw [←e];omega)
      rw [←e,ite_eq_right (by omega)] at t
      exact decEven _ _ _ (by omega) (by omega) (by omega) t
     obtain ⟨N,hN⟩ : ∃ N, 3*b=N+4 := ⟨3*b-4,by omega⟩
     obtain ⟨j,hj⟩ : ∃ j, i=j+3 := ⟨i-3,by omega⟩
     have c := ev 1 (by decide)
     have u := ev 2 (by decide)
     have v := ev 3 (by decide)
     simp only [hN,hj] at c u v tr o
     change binom (N+2+1) (j+2+1)%4=2 at tr
     change binom (N+2) (j+2)%2=0 at c
     have w := highK N j u v
     have sl : Varies (fun t => -K (N+2) (j+2) t) (N+4-1) 1 := by
      intro a x l
      obtain ⟨z,hz⟩ := w a x l
      exact ⟨-z,by dsimp;rw [Int.mul_neg,←hz];omega⟩
     have g := half (kslope (N+2) (j+2)) (by rw [zeroK];omega) (by rw [zeroK];omega) sl
     have z := after (N+2) (j+2) (by omega) o 1 (by omega) (by omega) (by omega)
     have eq : U b i=(fun t => K (3*b-1) i t/2) := by funext t; simp [U,hi,mid]
     rw [eq,hj,hN]
     refine ⟨_,g,?_,?_⟩
     · change K (N+2+1) (j+2+1) 0/2%2=1; rw [zeroK];omega
     · rw [zeroK];omega
   · unfold Mid at mid
     rw [ite_eq_right mid] at tr
     have eq : U b i=K (3*b-1) i := by funext t;simp [U,hi,Mid,mid]
     rw [eq]
     cases i with
     | zero =>
      refine ⟨fun _=>0,⟨?_,?_⟩,by rw [zeroK];omega,by decide⟩
      · intro a j _;simp
      · intro j _
        have aux (l : List Int) : coeff l 1=1 := by
         induction l with
         | nil => rfl
         | cons a l ih => rw [coeff,c0];simp [ih]
        simp [K,aux]
     | succ i =>
      obtain ⟨N,hN⟩ : ∃ N, 3*b=N+2 := ⟨3*b-2,by omega⟩
      rw [hN] at tr o ⊢
      change binom (N+1) (i+1)%2=1 at tr
      have z := after N i (by omega) o 0 (by simp) (by simpa using tr) (by simp)
      simp only [Nat.zero_add,Nat.div_one] at z
      refine ⟨_,kslope N i,by change K (N+1) (i+1) 0%2=1;rw [zeroK];omega,?_⟩
      rw [zeroK];omega
 · unfold Nice
   refine ⟨fun _=>i,⟨?_,?_⟩,by simp [U,hi],rfl⟩
   · intro a j _;simp
   · intro j _;simp [U,hi];grind




theorem niceProd {n i k : Nat} {f t : Nat → Int} (e : 1<n) (v : Nice n f i) (u : Nice n t k) :
 Nice n (fun j=>f j*t j) (i+k) := by
 obtain ⟨g,h,a,c⟩ := v
 obtain ⟨r,w,b,d⟩ := u
 refine ⟨fun j=>g j*t (j+1)+f j*r j,⟨?_,?_⟩,?_,?_⟩
 · have g1 := varProd g (fun j=>t (j+1)) _ _ h.1 (by
    intro m j l;dsimp;rw [show j+2^m+1=j+1+2^m by omega];exact varied w m (j+1) (by omega))
   have g2 := varProd f r _ _ (by intro m j l;exact varied h m j (by omega)) w.1
   intro m j l
   obtain ⟨x,hx⟩ := g1 m j l
   obtain ⟨y,hy⟩ := g2 m j l
   exact ⟨x+y,by dsimp at *;rw [Int.mul_add,←hx,←hy];omega⟩
 · intro j l;dsimp;have := h.2 j l;have := w.2 j l;grind
 · dsimp;rw [Int.mul_emod,a,b];decide
 · have z := parity (varied w) 1 e
   dsimp;rw [Int.add_emod,Int.mul_emod,Int.mul_emod (f 0),a,z,b,c,d];omega


theorem niceWt (h b : Nat) (e : b=2^h) (lb : 4≤b) (l : List Nat) :
 Nice (3*b) (wt (U b) l) l.sum := by
 induction l with
 | nil =>
  refine ⟨fun _=>0,⟨?_,?_⟩,by simp [wt],by simp⟩
  · intro a j _;simp
  · intro j _;simp [wt]
 | cons i l ih => exact niceProd (by omega) (row h b e lb i) ih

def cols (b t : Nat) := (List.range b).map (fun j=>t+j)

theorem blockMoment (h b : Nat) (e : b=2^h) (lb : 4≤b) (t : Nat)
 (l : List Nat) (ht : t+b≤3*b) :
 ∃ z : Int, moment (U b) (cols b t) l=2^h*(1+(l.sum:Int)+2*z) := by
 obtain ⟨g,v,a,c⟩ := niceWt h b e lb l
 have h1 : 1≤h := by by_cases k : h=0 <;> simp_all <;> omega
 obtain ⟨z,hz⟩ := momentSlope (slopeShift v t b ht) h h1 (by omega)
 have o := parity (varied v) t (by omega)
 have r := parity v.1 t (by omega)
 rw [Nat.add_zero,←e] at hz
 let x := (wt (U b) l t + g t - 1 - (l.sum:Int))/2
 have ex : wt (U b) l t + g t=1+(l.sum:Int)+2*x := by unfold x;omega
 refine ⟨x+z,?_⟩
 unfold moment cols
 rw [List.map_map]
 change S (fun j=>wt (U b) l (t+j)) b=_
 rw [hz,ex];grind

def factor (b i : Nat) : Int := if Mid b i then 2 else 1
theorem normalize (h b : Nat) (e : b=2^h) (i j : Nat) (hi : i<3*b) (hj : j<3*b) :
 factor b i*U b i j=K (3*b-1) i j := by
 unfold factor U
 rw [ite_eq_left hi];split
 · rename_i m
   have tr := tripleRow h i (by rw [←e];exact hi)
   rw [←e,ite_eq_left (show b≤i ∧ i<2*b from m)] at tr
   have r := parity (kVar (3*b-1) i) j (by omega)
   rw [zeroK] at r;omega
 · simp
end Krawtchouk.More

