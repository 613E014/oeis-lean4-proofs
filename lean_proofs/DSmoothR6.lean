import DigProdCoreR6
namespace DigProd
open SRSTriangle
set_option maxHeartbeats 2000000
structure Base (s : Nat) (d : List Nat) (b : Nat) : Prop where
 pos : 1≤s
 cover : Cover s d
 bd : Bound d b

structure Stage (p : Nat) (u : List Nat) (c s : Nat) (d : List Nat) (b : Nat) : Prop where
 prime : IsPrime p
 fixed : Bound u c
 base : Base s d b
 still : ∀ t, t ∣ s → ¬p ∣ t → t ∈ u

variable {p : Nat} {u : List Nat} {c s : Nat} {d : List Nat} {b : Nat} {f : Nat → Prop}
theorem start (g : Base s d b) (h : IsPrime p) : Stage p d b s d b :=
 ⟨h,g.bd,g,fun t ht _ => g.cover t ht⟩
theorem improve {v} (g : Stage p u c s d b) (h : Bound d v) : Stage p u c s d v :=
 ⟨g.prime,g.fixed,⟨g.base.pos,g.base.cover,h⟩,g.still⟩
theorem moveUp {z} (g : Stage p u c s d b) (h : c≤z ∧ b^22*p^21 ≤ (z-c)^22) :
 Stage p u c (s*p) (ext p u d) z := by
 have hp := g.prime.1
 refine ⟨g.prime,g.fixed,⟨Nat.mul_pos g.base.pos (by omega),extend g.base.cover g.still g.prime,?_⟩,?_⟩
 · intro x hx; exact step (g.base.bd _ (Nat.mul_pos (by omega) hx)) (g.fixed _ hx) h
 · intro t ht e
   obtain ⟨x,eq⟩ := ht
   have hpx := (dvd_of_prime_dvd_mul g.prime (show p ∣ t*x by rw [←eq]; exact Nat.dvd_mul_left _ _)).resolve_left e
   obtain ⟨y,rfl⟩ := hpx
   exact g.still _ ⟨y,Nat.eq_of_mul_eq_mul_right (show 0<p by omega) (by rw [eq]; ac_rfl)⟩ e

def Tower (p : Nat) (f : Nat → Prop) (s : Nat) := ∀ n : Nat, f (s*p^n)
def Good (t : Nat) (f : Nat → Prop) := ∀ {s d b}, Base s d b → b≤t*s → f s

theorem join {p s} (h : f s) (t : Tower p f (s*p)) : Tower p f s := by
 intro n
 cases n with
 | zero => simpa
 | succ n => rw [Nat.pow_succ',←Nat.mul_assoc]; exact t n

theorem stay {t : Nat} (ok : Good t f) (g : Stage p u c s d b)
 (l : b≤t*s) (h : c≤t*s*p ∧ (t*s)^22*p^21≤(t*s*p-c)^22) : Tower p f s := by
 intro n
 induction n generalizing s d b with
 | zero => rw [Nat.pow_zero,Nat.mul_one]; exact ok g.base l
 | succ n ih =>
   rw [Nat.pow_succ',←Nat.mul_assoc]
   have w := moveUp g (z:=t*s*p) ⟨h.1,Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left l 22)) h.2⟩
   apply ih w (by rw [Nat.mul_assoc];exact Nat.le_refl _)
   have hp := g.prime.1
   rw [←Nat.mul_assoc]
   have lc := Nat.le_mul_of_pos_right c (show 0<p by omega)
   have e := Nat.mul_le_mul_right p h.1
   refine ⟨by omega,?_⟩
   have m := Nat.mul_le_mul_right (p^22) h.2
   rw [Nat.mul_right_comm,←Nat.mul_pow,←Nat.mul_pow,Nat.sub_mul] at m
   exact Nat.le_trans m (Nat.pow_le_pow_left (by omega) _)

theorem scale {v w t : Nat} (g : Stage p u c s d b) (a : b≤v*s) (l : c≤w*s)
 (h : w≤t*p ∧ v^22*p^21 ≤ (t*p-w)^22) :
 Stage p u c (s*p) (ext p u d) (t*(s*p)) := by
 have e := Nat.mul_le_mul_right s h.1
 rw [Nat.mul_right_comm t] at e
 have m := Nat.mul_le_mul_right (s^22) h.2
 rw [Nat.mul_right_comm,←Nat.mul_pow,←Nat.mul_pow,Nat.sub_mul,Nat.mul_right_comm t,Nat.mul_assoc t] at m
 exact moveUp g ⟨by rw [←Nat.mul_assoc];omega,Nat.le_trans
  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left a _)) (Nat.le_trans m (Nat.pow_le_pow_left (by omega) _))⟩



theorem stable {t w} (ok : Good t f) (g : Stage p u c s d b) (l : b≤t*s)
 (j : c≤w*s) (h : w≤t*p ∧ t^22*p^21 ≤ (t*p-w)^22) : Tower p f s := by
 apply stay ok g l
 have e := Nat.mul_le_mul_right s h.1
 rw [Nat.mul_right_comm t] at e
 have m := Nat.mul_le_mul_right (s^22) h.2
 rw [Nat.mul_right_comm,←Nat.mul_pow,←Nat.mul_pow,Nat.sub_mul,Nat.mul_right_comm t] at m
 exact ⟨by omega,Nat.le_trans m (Nat.pow_le_pow_left (by omega) _)⟩

def Last (s : Nat) := Goal s 11
theorem okLast : Good 999999 Last := by
 intro s d b g h
 have := g.pos
 exact autoGoal g.pos g.cover ⟨g.bd 1 (by decide),fun x hx => g.bd x (by omega)⟩ (by unfold D;omega) (by decide)
theorem okSeven : Good 940000 (Tower 7 Last) := by
 intro s d b g h
 apply join (okLast g (by omega))
 have a := scale (t:=999999) (start g isPrime_7) h h (by decide)
 exact stable (w:=134286) okLast a (Nat.le_refl _) (by omega) (by decide)

theorem okThree : Good 700000 (Tower 3 (Tower 7 Last)) := by
 intro s d b g h
 apply join (okSeven g (by omega))
 have a := scale (t:=900000) (start g isPrime_3) h h (by decide)
 apply join (okSeven a.base (by omega))
 have t := scale (t:=940000) (w:=233334) a (Nat.le_refl _) (by omega) (by decide)
 exact stable (w:=77778) okSeven t (Nat.le_refl _) (by omega) (by decide)

theorem two : IsPrime 2 := isPrime_of_no_small_dvd (B:=2) (by decide) (by decide) (by decide)
theorem seed : Base 1 [1] 1110000 := by
 refine ⟨by decide,fun t ht => by simp [Nat.eq_one_of_dvd_one ht],?_⟩
 intro x hx
 unfold B
 rw [F,F,Nat.one_mul,Nat.add_zero,Nat.mul_pow]
 have h := Nat.mul_le_mul_left (D^22) (digit x)
 rw [←Nat.mul_assoc] at h
 exact Nat.le_trans h (Nat.mul_le_mul_right _ (by decide))

theorem branch {p : Nat} (g : Tower p (Tower 3 (Tower 7 Last)) 1)
 (hp : IsPrime p) (n : Nat) (hn : 1≤n)
 (h : (p=2 ∧ ¬5∣n) ∨ (p=5 ∧ ¬2∣n)) : Win n := by
 obtain ⟨i,m,e,r,hm⟩ := extract_prime_power hn hp
 obtain ⟨j,t,e',r',ht⟩ := extract_prime_power hm isPrime_3
 obtain ⟨k,u,e'',r'',hu⟩ := extract_prime_power ht isPrime_7
 have y : Rough u 11 := by
  intro q pr d
  have t1 : q∣t := by rw [e'']; exact Nat.dvd_trans d (Nat.dvd_mul_left ..)
  have m1 : q∣m := by rw [e']; exact Nat.dvd_trans t1 (Nat.dvd_mul_left ..)
  have n1 : q∣n := by rw [e]; exact Nat.dvd_trans m1 (Nat.dvd_mul_left ..)
  have g1 := pr.1
  have g2 := pr.2 2
  have g3 := pr.2 3
  have g5 := pr.2 5
  have qne (a : Nat) (ne : ¬a ∣ m) : q≠a := fun f => ne (f ▸ m1)
  have np := qne p r
  have nt : q≠3 := fun f => r' (f ▸ t1)
  have nu : q≠7 := fun f => r'' (f ▸ d)
  rcases h with ⟨hp,h5⟩|⟨hp,h2⟩
  · have nq : q≠5 := fun f => h5 (f ▸ n1)
    omega
  · have nq : q≠2 := fun f => h2 (f ▸ n1)
    omega
 have ans := g i j k u hu y
 rw [Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc,←e'',←e',←e] at ans
 exact ans
end DigProd
