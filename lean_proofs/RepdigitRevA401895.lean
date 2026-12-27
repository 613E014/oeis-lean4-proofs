import Std
set_option linter.all false
set_option maxHeartbeats 4000000
namespace Decimal

-- Least significant digit first, fixed width including internal zeroes.
def val : List Nat → Nat
| [] => 0
| a::l => a+10*val l
def rev : List Nat → Nat
| [] => 0
| a::l => rev l + 10^l.length*a
def ones : Nat → Nat
| 0 => 0
| n+1 => 1+10*ones n
theorem exactRep (n : Nat) : 9*ones n+1=10^n := by
 induction n with
 | zero => rfl
 | succ n ih => rw [ones,Nat.pow_succ]; omega
theorem decimal (n d : Nat) : d*(10^n-1)/9=d*ones n := by
 rw [←exactRep,Nat.add_sub_cancel,show d*(9*ones n)=d*ones n*9 by grind]
 exact Nat.mul_div_cancel _ (by decide)

-- Pal k v c represents 2k+1 symmetric nonnegative coefficients with center c.
inductive Pal : Nat → Nat → Nat → Prop
| mid (c) : Pal 0 c c
| wrap {k v c} (b) : Pal k v c → Pal (k+1) (b+10*v+10^(2*k+2)*b) c

theorem plus {k v c} (h : Pal k v c) {w d} (g : Pal k w d) : Pal k (v+w) (c+d) := by
 induction h generalizing w d with
 | mid c => cases g; exact .mid _
 | @wrap k v c b h ih =>
  cases g with
  | @wrap _ u e a hg =>
   have := Pal.wrap (b+a) (ih hg)
   exact (show ∀ {x y : Nat}, x=y → Pal (k+1) y _ → Pal (k+1) x _ from by intros; subst_vars; assumption) (by grind) this
theorem scale {k v c} (h : Pal k v c) (a : Nat) : Pal k (a*v) (a*c) := by
 induction h with
 | mid => exact .mid _
 | @wrap k v c b h ih =>
   have := Pal.wrap (a*b) ih
   exact (show ∀ {x y : Nat}, x=y → Pal (k+1) y _ → Pal (k+1) x _ from by intros; subst_vars; assumption) (by grind) this

theorem mirror (l : List Nat) : Pal l.length (val l + 10^(l.length+1)*rev l) 0 := by
 induction l with
 | nil => exact .mid 0
 | cons a l ih =>
  rw [List.length_cons,val,rev]
  have eq : a+10*val l+10^(l.length+1+1)*(rev l+10^l.length*a) =
     a+10*(val l+10^(l.length+1)*rev l)+10^(2*l.length+2)*a := by
    rw [show 2*l.length+2=l.length+1+1+l.length by omega,Nat.pow_add 10 (l.length+1+1),
        Nat.pow_succ 10 (l.length+1)]
    grind
  rw [eq]; exact .wrap a ih

def energy : List Nat → Nat
| [] => 0
| a::l => a*a+energy l
theorem core (l : List Nat) (h : l ≠ []) : Pal (l.length-1) (val l*rev l) (energy l) := by
 induction l with
 | nil => contradiction
 | cons a l ih =>
  rcases l with _|⟨b,l⟩
  · simp [val,rev,energy]; exact .mid _
  let t := b::l
  have recu := ih (by simp)
  have inner : Pal t.length (10*(val t*rev t)) (energy t) := by
   simpa [t] using Pal.wrap 0 recu
  have ctr : Pal t.length (10^t.length*(a*a)) (a*a) := by
   generalize t.length=n
   induction n with
   | zero => simpa using Pal.mid (a*a)
   | succ n hi => simpa [Nat.pow_succ,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Pal.wrap 0 hi

  -- val t + 10^(len+1)*rev t occurs for the opposite digit orientation.
  have mir : Pal t.length (rev t+10^(t.length+1)*val t) 0 := by
   have hr (u : List Nat) : val u.reverse=rev u ∧ rev u.reverse=val u := by
    have app (p : List Nat) (x : Nat) :
        val (p++[x])=val p+10^p.length*x ∧ rev (p++[x])=x+10*rev p := by
      induction p with
      | nil => simp [val,rev]
      | cons y p hp =>
       simp [val,rev,hp,Nat.pow_succ]; grind
    induction u with
    | nil => simp [val,rev]
    | cons x u hu => simp [val,rev,app,hu]
   simpa [hr] using mirror t.reverse
  have whole := plus ctr (plus (scale mir a) inner)
  rw [List.length_cons,Nat.add_sub_cancel,val,rev,energy]
  change Pal t.length ((a+10*val t)*(rev t+10^t.length*a)) (a*a+energy t)
  rw [show (a+10*val t)*(rev t+10^t.length*a) =
    10^t.length*(a*a)+(a*(rev t+10^(t.length+1)*val t)+10*(val t*rev t)) by
      rw [Nat.pow_succ]; grind]
  simpa using whole


theorem peel {k v c} (h : Pal k v c) (d : Nat) (hd : d ≤ 9)
 (eq : v=d*ones (2*k+1)) : c=d := by
 induction h with
 | mid => simpa [ones] using eq
 | @wrap k v c b h ih =>
  have rep : ones (2*(k+1)+1)=1+10*ones (2*k+1)+10^(2*k+2) := by
   have f := exactRep (2*(k+1)+1)
   rw [show 2*(k+1)+1=2*k+2+1 by omega,Nat.pow_succ 10 (2*k+2)] at f
   rw [show 2*(k+1)+1=2*k+2+1 by omega]
   have g := exactRep (2*k+1)
   rw [show 2*k+2=2*k+1+1 by omega,Nat.pow_succ 10 (2*k+1)] at f ⊢
   omega
  have top : b ≤ d := by
   apply Nat.le_of_not_lt; intro lt
   have f := exactRep (2*(k+1)+1)
   rw [show 2*(k+1)+1=2*k+2+1 by omega,Nat.pow_succ 10 (2*k+2)] at f
   have u := Nat.mul_le_mul_left (10^(2*k+2)) (show d+1 ≤ b by omega)
   have g := congrArg (fun z => d*z) f
   simp only [Nat.mul_add,Nat.mul_one] at g
   have q := Nat.mul_le_mul_right (10^(2*k+2)) hd
   grind
  have low : b=d := by
   have dv : ∃ z, 10^(2*k+2)=10*z := by
    exact ⟨10^(2*k+1),by rw [Nat.pow_succ 10 (2*k+1),Nat.mul_comm]⟩
   obtain ⟨z,hz⟩ := dv
   rw [rep,hz,Nat.mul_add,Nat.mul_add,Nat.mul_one,
     show 10*z*b=10*(z*b) by grind,show d*(10*z)=10*(d*z) by grind,
     show d*(10*ones (2*k+1))=10*(d*ones (2*k+1)) by grind] at eq
   omega
  subst b; rw [rep] at eq; apply ih; grind


theorem tailEnergy (l : List Nat) : (rev l%10)*(rev l%10) ≤ energy l := by
 induction l with
 | nil => simp [rev,energy]
 | cons a l ih =>
  rw [rev,energy]
  cases l with
  | nil =>
    simp [rev]; exact Nat.mul_le_mul (Nat.mod_le _ _) (Nat.mod_le _ _)
  | cons b l =>
    rw [List.length_cons,Nat.pow_succ,show 10^l.length*10*a=10*(10^l.length*a) by grind,
        Nat.add_mul_mod_self_left]
    omega

theorem odd (l : List Nat) (m d : Nat) (len : l.length=m) (hm : 2 ≤ m)
 (lo : 1 ≤ d) (hd : d ≤ 9) :
 val l*rev l ≠ d*(10^(2*m-1)-1)/9 := by
 intro eq; rw [decimal] at eq
 have c := core l (by intro h; simp [h] at len; omega)
 have cen := peel c d hd (by rw [show 2*(l.length-1)+1=2*m-1 by omega]; exact eq)
 have digit : (val l%10)*(rev l%10)%10=d := by
  rw [←Nat.mul_mod,eq,show 2*m-1=(2*m-2)+1 by omega,ones,Nat.mul_add,Nat.mul_one,
   show d*(10*ones (2*m-2))=10*(d*ones (2*m-2)) by grind]; omega
 have prod : d ≤ (val l%10)*(rev l%10) := digit ▸ Nat.mod_le _ _
 have en : (val l%10)*(val l%10)+(rev l%10)*(rev l%10) ≤ energy l := by
  match l with
  | [] => simp [val,rev,energy]
  | [a] => simp at len; omega
  | a::b::t =>
    rw [val,rev,energy,List.length_cons,Nat.pow_succ,
      show 10^t.length*10*a=10*(10^t.length*a) by grind,
      Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.mod_le _ _) (Nat.mod_le _ _)) (tailEnergy _)
 have am (x y : Nat) : 2*(x*y) ≤ x*x+y*y := by
  rcases Nat.le_total x y with h|h <;> obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h <;>
    rw [hz] <;> grind
 have := am (val l%10) (rev l%10)
 omega


theorem modEleven (l : List Nat) :
 11 ∣ val l+10^l.length*rev l ∧ 11 ∣ rev l+10^l.length*val l := by
 induction l with
 | nil => simp [val,rev]
 | cons a l ih =>
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ih
  have aux (k : Nat) : 11 ∣ 1+10*(10^k*10^k) := by
   induction k with
   | zero => exact ⟨1,rfl⟩
   | succ k hk =>
    obtain ⟨t,ht⟩ := hk
    rw [Nat.pow_succ]
    exact ⟨t+90*(10^k*10^k),by grind⟩
  obtain ⟨w,hw⟩ := aux l.length
  rw [val,rev,List.length_cons,Nat.pow_succ]
  constructor
  · refine ⟨10*u+a*w,?_⟩
    have := congrArg (fun x => a*x) hw
    grind
  · exact ⟨v+9*(10^l.length*val l)+10^l.length*a,by grind⟩

theorem modThree (l : List Nat) : val l%3=rev l%3 := by
 induction l with
 | nil => rfl
 | cons a l ih =>
  have aux (k : Nat) : 10^k%3=1 := by
   induction k with
   | zero => rfl
   | succ k hk => rw [Nat.pow_succ]; omega
  rw [val,rev,Nat.add_mod (rev l),Nat.mul_mod (10^l.length),aux,Nat.one_mul]; omega

theorem prime11 (x y : Nat) (h : 11 ∣ x*y) : 11 ∣ x ∨ 11 ∣ y := by
 have test : ∀ a b : Fin 11, a.val*b.val%11=0 → a.val=0 ∨ b.val=0 := by decide
 have eq := Nat.mod_eq_zero_of_dvd h
 rw [Nat.mul_mod] at eq
 have := test ⟨x%11,by omega⟩ ⟨y%11,by omega⟩ eq
 simp only at this; omega

theorem both (l : List Nat) (h : 11 ∣ val l*rev l) : 121 ∣ val l*rev l := by
 obtain ⟨h1,h2⟩ := modEleven l
 change 11*11 ∣ val l*rev l
 apply Nat.mul_dvd_mul
 all_goals
  rcases prime11 _ _ h with g|g
  all_goals
   obtain ⟨z,hz⟩ := g
   have f : 10^l.length*(11*z)=11*(10^l.length*z) := by grind
   rw [hz] at h1 h2
   try rw [f] at h1
   try rw [f] at h2
   omega


theorem even (l : List Nat) (m d : Nat) (len : l.length=m)
 (lo : 1 ≤ d) (hd : d ≤ 9) (eq : val l*rev l=d*(10^(2*m)-1)/9) :
 11 ∣ m ∧ (d=6 → 33 ∣ m) := by
 rw [decimal] at eq


 have mods (k : Nat) : ∃ w, ones (2*k)=11*(k+33*w) := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
   obtain ⟨w,hw⟩ := ih
   refine ⟨3*k+100*w,?_⟩
   rw [show 2*(k+1)=2*k+1+1 by omega,ones,ones,hw]; omega
 obtain ⟨w,hw⟩ := mods m
 rw [hw,show d*(11*(m+33*w))=11*(d*(m+33*w)) by grind] at eq
 have b := both l ⟨_,eq⟩
 rw [eq] at b
 have t := prime11 d (m+33*w) (by omega)
 have mul : 11 ∣ m := by omega
 refine ⟨mul,?_⟩
 intro six; subst d
 have h : 3 ∣ val l*rev l := by omega
 have r := modThree l
 have zero := Nat.mod_eq_zero_of_dvd h
 rw [Nat.mul_mod,r] at zero
 have a : rev l%3=0 := by
  rcases (show rev l%3=0 ∨ rev l%3=1 ∨ rev l%3=2 by omega) with t|t|t <;>
   rw [t] at zero <;> omega
 have nine : 3*3 ∣ val l*rev l := Nat.mul_dvd_mul (by omega) (by omega)
 omega




theorem modNine (l : List Nat) : val l%9=rev l%9 := by
 induction l with
 | nil => rfl
 | cons a l ih =>
  have aux (k : Nat) : 10^k%9=1 := by
   induction k with
   | zero => rfl
   | succ k hk => rw [Nat.pow_succ]; omega
  rw [val,rev,Nat.add_mod (rev l),Nat.mul_mod (10^l.length),aux,Nat.one_mul]; omega

theorem blocks (k : Nat) : ∃ z, 6*ones (2*(3*k))=36*k+81*z := by
 induction k with
 | zero => exact ⟨0,rfl⟩
 | succ k ih =>
  obtain ⟨z,hz⟩ := ih
  refine ⟨8230+444444*k+1000000*z,?_⟩
  rw [show 2*(3*(k+1))=2*(3*k)+6 by omega,ones,ones,ones,ones,ones,ones]
  omega

theorem stronger (l : List Nat) (m : Nat) (len : l.length=m)
 (eq : val l*rev l=6*(10^(2*m)-1)/9) :
 33 ∣ m ∧ (m%9=3 ∨ 27 ∣ m) := by
 have d := (even l m 6 len (by decide) (by decide) eq).2 rfl
 refine ⟨d,?_⟩
 obtain ⟨k,rfl⟩ := (show 3 ∣ m by omega)
 obtain ⟨z,hz⟩ := blocks k
 rw [decimal,hz] at eq
 have r := modNine l
 have b := Nat.mod_eq_zero_of_dvd (show 3 ∣ val l*rev l by omega)
 rw [Nat.mul_mod,modThree] at b
 have a : rev l%3=0 := by
  rcases (show rev l%3=0 ∨ rev l%3=1 ∨ rev l%3=2 by omega) with t|t|t <;>
   rw [t] at b <;> omega
 obtain ⟨x,hx⟩ := (show 3 ∣ val l by omega)
 obtain ⟨y,hy⟩ := (show 3 ∣ rev l by omega)
 rw [hx,hy,show 3*x*(3*y)=9*(x*y) by grind] at eq
 rw [hx,hy] at r
 have e : x%3=y%3 := by omega
 rcases (show y%3=0 ∨ y%3=1 ∨ y%3=2 by omega) with t|t|t
 · have : 3*3 ∣ x*y := Nat.mul_dvd_mul (by omega) (by omega)
   omega
 · have : x*y%3=1 := by rw [Nat.mul_mod,e,t]
   omega
 · have : x*y%3=1 := by rw [Nat.mul_mod,e,t]
   omega
end Decimal
#print axioms Decimal.odd
#print axioms Decimal.even
#print axioms Decimal.stronger
