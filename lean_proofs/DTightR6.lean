import DigProdCoreR6
namespace DigProd
set_option maxHeartbeats 3000000
def peakT (l r : Nat) : Nat :=
 if l/10 < r/10 then max (P r) (9*max (if l<10 then 1 else 0) (peakT (l/10) (r/10-1))) else P r
termination_by r
decreasing_by omega



theorem peakBoundT {l y r : Nat} (a : l≤y) (b : y≤r) : P y≤peakT l r := by
 induction r using Nat.strongRecOn generalizing l y with
 | ind r ih =>
  have same (eq : y/10=r/10) : P y ≤ P r := by
   rw [P]; conv => rhs; rw [P]
   split <;> split <;> try omega
   rw [eq]; exact Nat.mul_le_mul_left _ (by omega)
  rw [peakT]
  split
  · by_cases e : y/10=r/10
    · exact Nat.le_trans (same e) (Nat.le_max_left ..)
    apply Nat.le_trans _ (Nat.le_max_right ..)
    rw [P]; split
    · rw [ite_eq_left (show l<10 by omega)];omega
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) (Nat.le_trans (ih (r/10-1) (by omega)
      (y:=y/10) (l:=l/10) (by omega) (by omega)) (Nat.le_max_right ..))
  · exact same (by omega)

def QT (h r : Nat) : List Nat → Nat
| [] => 0
| t::d => peakT (t*h) (t*(h+1)-1) * (t*r%10) + QT h r d

theorem qboundT {h k x : Nat} (hl : 10≤h) (lo : 10*h*10^k≤x)
 (hi : x<10*(h+1)*10^k) (d : List Nat) : F d x ≤ QT h (x%10) d * 9^k := by
 induction d with
 | nil => simp [F,QT]
 | cons t d ih =>
  rw [F,QT,Nat.add_mul]
  apply Nat.add_le_add _ ih
  by_cases e : t=0
  · simp [e,P]
  have l : t*h*(10*10^k)≤t*x := Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left t lo)
  have u : t*x<t*(h+1)*(10*10^k) := by
   have g := Nat.mul_lt_mul_of_pos_left hi (show 0<t by omega); exact Nat.lt_of_lt_of_eq g (by ac_rfl)
  have p := Nat.pow_pos (a:=10) (n:=k) (by decide)
  have m : 10^k≤t*x/10 := by
   have := Nat.le_mul_of_pos_left (10*10^k) (Nat.mul_pos (by omega : 0<t) (by omega : 0<h)); omega
  have L : t*h≤t*x/10/10^k := by
   rw [Nat.div_div_eq_div_mul,Nat.le_div_iff_mul_le (by omega)]; exact l
  have U : t*x/10/10^k≤t*(h+1)-1 := by
   rw [Nat.div_div_eq_div_mul]; have := (Nat.div_lt_iff_lt_mul (by omega : 0<10*10^k)).mpr u; omega
  have g := Nat.le_trans (peel _ k m) (Nat.mul_le_mul_right _ (peakBoundT L U))
  rw [P,ite_eq_right (by omega),Nat.mul_right_comm _ (t*(x%10)%10)]
  have eq : t*x%10=t*(x%10)%10 := by rw [Nat.mul_mod t x,Nat.mul_mod t (x%10),Nat.mod_mod]
  rw [eq]; exact Nat.mul_le_mul_right _ g


def prefT (d : List Nat) (b : Nat) : Bool :=
 all (fun h => all (fun r => decide ((D*QT (10+h) r d)^22≤b^22*(10*(10+h))^21)) 10) 90




theorem prefBoundT {d b v} (h : prefT d b) (g : small d b v) (x : Nat) (l : v≤x) : B d b x := by
 by_cases e : x<100
 · have t := each g (i:=x-v) (by omega)
   simp only [Nat.sub_add_cancel l,decide_eq_true_eq] at t
   exact t
 obtain ⟨k,y,hy,u,a,c⟩ := decLen x (by omega)
 have r := each (each h (i:=y-10) (by omega)) (i:=x%10) (by omega)
 simp only [Nat.add_sub_of_le hy,decide_eq_true_eq] at r
 have j := Nat.pow_le_pow_left (Nat.mul_le_mul_left D (qboundT hy a c d)) 22
 rw [←Nat.mul_assoc,Nat.mul_pow (D*_),Nat.pow_right_comm 9] at j
 have t := Nat.mul_le_mul r (Nat.pow_le_pow_left (show 9^22≤10^21 by decide) k)
 rw [Nat.mul_assoc,Nat.pow_right_comm 10 21,←Nat.mul_pow (10*y)] at t
 exact Nat.le_trans j (Nat.le_trans t (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a _)))


theorem bothT (d : List Nat) (b c : Nat) (l : c≤b) (p : prefT d c)
 (q : small d c 11) (r : small d b 1) : Bound d b ∧ Big d c := by
 refine ⟨?_,prefBoundT p q⟩
 apply prefBoundT _ r
 unfold prefT at *
 have aux (f : Nat → Bool) (n : Nat) (h : ∀ i, i<n → f i) : all f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [all,h _ (by omega),ih (fun i t => h i (by omega))];rfl
 apply aux; intro i hi; apply aux; intro j hj
 have e := each (each p hi) hj
 simp only [decide_eq_true_eq] at *
 exact Nat.le_trans e (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left l _))
end DigProd
