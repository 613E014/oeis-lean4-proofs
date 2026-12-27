import SternSquareA391251
namespace Stern

theorem powerGap (b k : Nat) : (b+1)^(k+1) ≤ b^(k+1)+(k+1)*(b+1)^k := by
 induction k with
 | zero => simp
 | succ k ih =>
  have u := Nat.mul_le_mul_right (b+1) ih
  have t := Nat.pow_le_pow_left (Nat.le_succ b) (k+1)
  rw [←Nat.pow_succ,Nat.add_mul,Nat.mul_add (b^(k+1)),←Nat.pow_succ,Nat.mul_one,
     Nat.mul_assoc (k+1),←Nat.pow_succ] at u
  rw [Nat.add_mul (k+1),Nat.one_mul]
  simp only [Nat.succ_eq_add_one] at u t ⊢
  omega

theorem dividesEnd (b k : Nat) : b+1 ∣ b^(2*k+1)+1 := by
 cases b with
 | zero => simp
 | succ c =>
  induction k with
  | zero => simp
  | succ k ih =>
   rw [show 2*(k+1)+1=2*k+1+2 by omega,Nat.pow_add]
   obtain ⟨x,hx⟩ := ih
   refine ⟨(c+1)^(2*k+1)*c+x,?_⟩
   have hsq : (c+1)^2 = (c+1+1)*c + 1 := by
    simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul];omega
   rw [hsq,Nat.mul_add,Nat.mul_one,Nat.add_assoc,hx,Nat.mul_add,Nat.mul_left_comm]

theorem lowOnes {x n : Nat} (h : 2^n∣x+1) (i : Nat) (l : i<n) : x/2^i%2=1 := by
 obtain ⟨a,g⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show i+1≤n by omega)) h
 rw [Nat.pow_succ',Nat.mul_assoc,←Nat.mul_left_comm] at g
 have p := Nat.pow_pos (a:=2) (n:=i) (by decide)
 have q : 1≤a := by by_cases e : a=0 <;> simp_all <;> omega
 have t : 2^i*(2*a-1)+2^i=2^i*(2*a) := by
  rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
 rw [bit _ _ (2*a-1) (by omega) (by rw [Nat.sub_add_cancel (by omega)];omega)];omega

theorem highOnes {x w : Nat} (h : ∀ i<w, x/2^i%2=x/2^(w-1-i)%2)
 (n : Nat) (l : n≤w) (lo : 2^n∣x+1) : 2^n ≤ x/2^(w-n)+1 := by
 induction n with
 | zero => simp
 | succ n ih =>
  have g := ih (by omega) (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ n)) lo)
  have r := (h n (by omega)).symm.trans (lowOnes lo _ (Nat.lt_succ_self n))
  rw [show w-1-n=w-(n+1) by omega] at r
  rw [show w-n=w-(n+1)+1 by omega,Nat.pow_succ,←Nat.div_div_eq_div_mul] at g
  rw [Nat.pow_succ];omega

theorem oddPowerBound (n d : Nat) (hn : 2≤n) (hd : 1<d) (odd : d%2=1)
 (h : Pal ((2^n-1)^d)) : 2^(n-1)<d := by
 apply Nat.lt_of_not_ge
 intro small
 obtain ⟨b,be⟩ : ∃ b, 2^n=b+1 := ⟨2^n-1,by have := Nat.pow_pos (a:=2) (n:=n) (by decide);omega⟩
 have db : 2*d≤b+1 := by
  rw [show n=n-1+1 by omega,Nat.pow_succ] at be;omega
 rw [be,Nat.add_sub_cancel] at h
 obtain ⟨w,l,u,h⟩ := h
 obtain ⟨k,rfl⟩ : ∃ k,d=k+1 := ⟨d-1,by omega⟩
 have a : (b+1)^(k+1) ≤ 2*b^(k+1) := by
  have t := Nat.mul_le_mul_right ((b+1)^k) db
  rw [Nat.mul_assoc,←Nat.pow_succ',Nat.succ_eq_add_one] at t
  have := powerGap b k;omega
 have q := Nat.pow_lt_pow_left (Nat.lt_succ_self b) (show k≠0 by omega)
 have r : b^(k+1)<(b+1)^(k+1) := Nat.pow_lt_pow_left (by omega) (by omega)
 have v : 2^(n*(k+1))=(b+1)^(k+1) := by rw [Nat.pow_mul,be]
 have ww : w=n*(k+1) := by
  rcases Nat.lt_trichotomy w (n*(k+1)) with e|e|e
  · have t := Nat.pow_le_pow_right (by decide : 0<2) (show w+1≤n*(k+1) by omega)
    rw [Nat.pow_succ] at t;omega
  · exact e
  · have t := Nat.pow_le_pow_right (by decide : 0<2) (show n*(k+1)+1≤w by omega)
    rw [Nat.pow_succ] at t;omega
 have div : 2^n ∣ b^(k+1)+1 := by
  rw [be,show k+1=2*(k/2)+1 by omega];exact dividesEnd _ _
 rw [Nat.mul_add,Nat.mul_one] at ww
 have t := highOnes h n (by omega) div
 rw [ww,Nat.add_sub_cancel,Nat.pow_mul,be] at t
 have j := (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega : 0<b+1))).mp (by omega : b≤b^(k+1)/(b+1)^k)
 have y := Nat.mul_lt_mul_of_pos_left q (by omega : 0<b)
 rw [←Nat.pow_succ'] at y
 simp only [Nat.succ_eq_add_one] at y;omega
end Stern
#print axioms Stern.oddPowerBound
