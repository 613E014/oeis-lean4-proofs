import DSmoothR6
import DFiniteR6
namespace DigProd
open SRSTriangle
set_option maxHeartbeats 2000000

theorem fsum (l r : List Nat) : F (l++r) 1 = F l 1 + F r 1 := by
 induction l with
 | nil => simp [F]
 | cons t l ih => simp [F,ih,Nat.add_assoc]
theorem multTen (l : List Nat) : F (l.map (10*·)) 1=0 := by
 induction l with
 | nil => rfl
 | cons t l ih =>
  rw [List.map_cons,F,Nat.mul_one,ih,P]
  split
  · omega
  · simp

theorem splitTen (k : Nat) (hk : 1≤k) : a (10*k) ≤ a (5*k) + a (2*k) := by
 let d := divisors (5*k) ++ divisors (2*k) ++ (divisors (10*k)).map (10*·)
 suffices c : Cover (10*k) d by
  have g := upper (by omega : 1≤10*k) c
  unfold d at g
  rw [fsum,fsum,multTen,Nat.add_zero] at g
  exact g
 intro t ht
 have pt : 1≤t := Nat.pos_of_dvd_of_pos ht (by omega)
 obtain ⟨y,e⟩ := ht
 simp only [d,List.mem_append]
 by_cases a2 : 2 ∣ y
 · obtain ⟨z,rfl⟩ := a2
   exact .inl (.inl ((mem_divisors_iff (by omega : 1≤5*k)).mpr ⟨pt,z,by
    rw [show t*(2*z)=2*(t*z) by ac_rfl] at e; omega⟩))
 by_cases a5 : 5 ∣ y
 · obtain ⟨z,rfl⟩ := a5
   exact .inl (.inr ((mem_divisors_iff (by omega : 1≤2*k)).mpr ⟨pt,z,by
    rw [show t*(5*z)=5*(t*z) by ac_rfl] at e; omega⟩))
 have t2 := (dvd_of_prime_dvd_mul two (show 2∣t*y by omega)).resolve_right a2
 have t5 := (dvd_of_prime_dvd_mul isPrime_5 (show 5∣t*y by omega)).resolve_right a5
 obtain ⟨z,rfl⟩ := (show 10∣t by omega)
 exact .inr (List.mem_map.mpr ⟨z,(mem_divisors_iff (by omega : 1≤10*k)).mpr
   ⟨by omega,Nat.dvd_trans (Nat.dvd_mul_left _ 10) ⟨y,e⟩⟩,rfl⟩)

theorem reduceTen (noTen : ∀ n, 1≤n → ¬10∣n → Win n) (n : Nat) (h : 798<n) : a n<n := by
 induction n using Nat.strongRecOn with
 | ind n ih =>
  by_cases g : 10∣n
  · obtain ⟨k,rfl⟩ := g
    have b := splitTen k (by omega)
    have bound (x : Nat) (hx : 1≤x) (lx : x<10*k) :
        a x≤2*x ∧ (400≤x → 5*a x<6*x) := by
     by_cases hi : 798<x
     · have := ih x lx hi; omega
     have t := finite x hx (by omega)
     simp only [check,decide_eq_true_eq] at t
     exact ⟨t.1,t.2.1⟩
    have := (bound (5*k) (by omega) (by omega)).2 (by omega)
    have := (bound (2*k) (by omega) (by omega)).1
    omega
  exact noTen n (by omega) g h

end DigProd
