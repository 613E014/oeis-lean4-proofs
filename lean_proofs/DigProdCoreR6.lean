import SRSTriangleA384704
open SRSTriangle
namespace DigProd
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
def P (x : Nat) : Nat := if x < 10 then x else P (x/10) * (x%10)
termination_by x
decreasing_by omega

def F : List Nat → Nat → Nat
| [], _ => 0
| t::d,x => P (t*x) + F d x

def a (n : Nat) := F (divisors n) 1

theorem digit (x : Nat) : P x ^ 22 ≤ 9 * x^21 := by
 induction x using Nat.strongRecOn with
 | ind x ih =>
  rw [P]
  split
  · rw [Nat.pow_succ,Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  · rw [Nat.mul_pow]
    have h := Nat.mul_le_mul (ih (x/10) (by omega)) (Nat.le_trans
      (Nat.pow_le_pow_left (show x%10≤9 by omega) 22) (show 9^22≤10^21 by decide))
    rw [Nat.mul_assoc,← Nat.mul_pow (x/10)] at h
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show x/10*10 ≤ x by omega) 21))

def Cover (s : Nat) (d : List Nat) := ∀ t, t ∣ s → t ∈ d
def ext (p : Nat) (u d : List Nat) := u ++ d.map (p*·)
theorem extend {s p : Nat} {d u : List Nat} (h : Cover s d)
 (g : ∀ t, t ∣ s → ¬p ∣ t → t ∈ u) (hp : IsPrime p) : Cover (s*p) (ext p u d) := by
 intro t ht
 unfold ext
 rw [List.mem_append]
 by_cases e : p ∣ t
 · obtain ⟨x,rfl⟩ := e
   rw [Nat.mul_comm s] at ht
   exact .inr (List.mem_map.mpr ⟨x,h x (Nat.dvd_of_mul_dvd_mul_left (by have := hp.1; omega) ht),rfl⟩)
 · obtain ⟨x,eq⟩ := ht
   have hx := (dvd_of_prime_dvd_mul hp (show p ∣ t*x by rw [←eq]; exact Nat.dvd_mul_left _ _)).resolve_left e
   obtain ⟨y,rfl⟩ := hx
   exact .inl (g _ ⟨y,Nat.eq_of_mul_eq_mul_right (show 0<p by have := hp.1;omega) (by rw [eq]; ac_rfl)⟩ e)
theorem fext (p x : Nat) (u d : List Nat) : F (ext p u d) x = F u x + F d (p*x) := by
 unfold ext
 induction u with
 | cons t u ih => simp only [List.cons_append,F,ih,Nat.add_assoc]
 | nil =>
   simp only [List.nil_append,F,Nat.zero_add]
   induction d with
   | nil => rfl
   | cons t d ih => simp only [List.map_cons,F,ih]; rw [show p*t*x=t*(p*x) by ac_rfl]

theorem mono {d u : List Nat} (hd : d.Nodup) (h : d ⊆ u) : F d 1 ≤ F u 1 := by
 induction d generalizing u with
 | nil => simp [F]
 | cons t d ih =>
   obtain ⟨l,r,eq⟩ := List.append_of_mem (show t ∈ u from h (by simp))
   subst u
   have g : F (l ++ t::r) 1 = P (t*1) + F (l++r) 1 := by
    clear h
    induction l with
    | nil => rfl
    | cons a l hl => simp only [List.cons_append,F,hl]; omega
   rw [g,F]
   simp only [List.nodup_cons] at hd
   apply Nat.add_le_add_left
   apply ih hd.2
   intro y hy
   have := h (show y ∈ t::d by simp [hy])
   simp at this ⊢
   grind

theorem upper {s d} (hs : 1≤s) (h : Cover s d) : a s ≤ F d 1 :=
 mono (nodup_of_pairwise_lt (divisors_strictly_sorted s))
   (fun {t} ht => h t ((mem_divisors_iff hs).mp ht).2)

abbrev D := 1000000
def B (d : List Nat) (b x : Nat) := (D*F d x)^22 ≤ b^22*x^21
def Bound (d : List Nat) (b : Nat) := ∀ x, 1≤x → B d b x
def Big (d : List Nat) (b : Nat) := ∀ x, 11≤x → B d b x

theorem unpow {u v : Nat} (h : u^22 ≤ v^22) : u≤v :=
 Nat.le_of_not_gt fun g => Nat.not_le_of_lt (Nat.pow_lt_pow_left g (by decide)) h

theorem combine {u v b c X : Nat} (hu : u^22≤b^22*X) (hv : v^22≤c^22*X) :
 (u+v)^22 ≤ (b+c)^22*X := by
 have aux (u v b c : Nat) (hu : u^22≤b^22*X) (hb : 0<b) (h : v*b≤u*c) :
     (u+v)^22 ≤ (b+c)^22*X := by
   have k := Nat.pow_le_pow_left (show (u+v)*b≤(b+c)*u by grind) 22
   rw [Nat.mul_pow,Nat.mul_pow] at k
   apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=22) hb)
   exact Nat.le_trans k (by rw [Nat.mul_assoc,Nat.mul_comm X]; exact Nat.mul_le_mul_left _ hu)
 by_cases e : b=0
 · subst b; simp at hu; simp [hu,hv]
 by_cases f : c=0
 · subst c; simp at hv; simp [hv,hu]
 rcases Nat.le_total (v*b) (u*c) with h|h
 · exact aux _ _ _ _ hu (by omega) h
 · rw [Nat.add_comm u,Nat.add_comm b]; exact aux _ _ _ _ hv (by omega) h

theorem step {d u : List Nat} {p x b c z : Nat}
 (hd : B d b (p*x)) (hu : B u c x) (h : c≤z ∧ b^22*p^21 ≤ (z-c)^22) :
 B (ext p u d) z x := by
 unfold B at *
 rw [fext,Nat.mul_add]
 rw [Nat.mul_pow p,←Nat.mul_assoc] at hd
 have k := combine hu (Nat.le_trans hd (Nat.mul_le_mul_right _ h.2))
 rwa [Nat.add_sub_of_le h.1] at k


theorem bmono {d : List Nat} {b c x : Nat} (h : B d b x) (l : b≤c) : B d c x :=
 Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left l _))
theorem pone {d b} (h : Bound d b) : D * F d 1 ≤ b :=
 unpow (by simpa [B] using h 1 (by decide))

def Rough (m k : Nat) := ∀ p, IsPrime p → p ∣ m → k≤p

theorem least {m k : Nat} (hm : 2≤m) (r : Rough m k) :
 ∃ p y, IsPrime p ∧ k≤p ∧ m=p*y ∧ Rough y p := by
 have aux : ∀ n, (∃ p, IsPrime p ∧ p ∣ m ∧ p≤n) →
    ∃ p, IsPrime p ∧ p ∣ m ∧ Rough m p := by
  intro n
  induction n with
  | zero => rintro ⟨p,hp,_,l⟩; have := hp.1; omega
  | succ n ih =>
   intro e
   by_cases z : ∃ p, IsPrime p ∧ p ∣ m ∧ p≤n
   · exact ih z
   obtain ⟨p,hp,h,l⟩ := e
   exact ⟨p,hp,h,fun q hq g => Nat.le_of_not_gt (fun t => z ⟨q,hq,g,by omega⟩)⟩
 obtain ⟨q,hq,h⟩ := exists_prime_dvd hm
 obtain ⟨p,hp,hp',rp⟩ := aux q ⟨q,hq,h,Nat.le_refl _⟩
 obtain ⟨y,eq⟩ := hp'
 exact ⟨p,y,hp,r _ hp ⟨y,eq⟩,eq,fun t ht g => rp _ ht (Nat.dvd_trans g ⟨p,by rw [eq,Nat.mul_comm]⟩)⟩

def Win (s : Nat) := 798<s → a s<s
def Goal (s k : Nat) := ∀ m, 1≤m → Rough m k → Win (s*m)
def Cut (s b c k : Nat) := c/k+2 ≤ D*s ∧ b^22 ≤ k*(D*s-(c/k+2))^22

theorem cutStep {s b c k p : Nat} (h : Cut s b c k) (l : k≤p) (hk : 1≤k) :
 c≤D*(s*p)-1 ∧ b^22*p^21 ≤ (D*(s*p)-1-c)^22 := by
 let t := c/k+2
 have e : c+1≤ t*p := by
  have r := Nat.div_add_mod c k
  have u := Nat.mod_lt c hk
  have g := Nat.mul_le_mul_left t l
  unfold t at *; rw [Nat.add_mul,Nat.mul_comm (c/k)] at g; omega
 have j := Nat.mul_le_mul_right p h.1
 rw [←Nat.mul_assoc]
 have y : (D*s-t)*p ≤ D*s*p-1-c := by rw [Nat.sub_mul]; unfold t at *; omega
 refine ⟨by unfold t at *;omega, Nat.le_trans ?_ (Nat.pow_le_pow_left y _)⟩
 rw [Nat.mul_pow,Nat.pow_succ p 21,←Nat.mul_assoc,Nat.mul_right_comm _ (p^21)]
 exact Nat.mul_le_mul_right _ (Nat.le_trans h.2 (by rw [Nat.mul_comm k]; exact Nat.mul_le_mul_left _ l))



def Band (d : List Nat) (b : Nat) := B d b 1 ∧ Big d b
theorem autoGoal {s d b k} (hs : 1≤s) (cover : Cover s d) (bd : Band d b)
 (hb : b<D*s) (hk : 11≤k) : Goal s k := by
 intro m
 induction m using Nat.strongRecOn generalizing s d b k with
 | ind m ih =>
  intro hm hr
  by_cases e : m=1
  · subst m; rw [Nat.mul_one]; intro _
    have h := unpow (show (D*F d 1)^22 ≤ b^22 by simpa [B] using bd.1)
    have := upper hs cover
    unfold D at *; omega
  obtain ⟨p,y,hp,l,r,f⟩ := least (by omega : 2≤m) hr
  have yy : 1≤y := by by_cases g : y=0 <;> simp_all <;> omega
  have ym : y<m := by have := Nat.mul_le_mul_right y (show 2≤p by omega); omega
  have cut : Cut s b b 11 := by
   have hw : b^22≤11*(D*s-(b/11+2))^22 := by
    have w : b*900≤(D*s-(b/11+2))*1000 := by unfold D at *; omega
    have v := Nat.pow_le_pow_left w 22
    rw [Nat.mul_pow,Nat.mul_pow] at v
    apply Nat.le_of_mul_le_mul_right _ (show 0<900^22 by decide)
    exact Nat.le_trans v (by rw [Nat.mul_comm 11, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by decide))
   exact ⟨by unfold D at *;omega,hw⟩
  have inc (x : Nat) (hx : 1≤x) (g : B d b x) : B (ext p d d) (D*(s*p)-1) x :=
   step (bd.2 _ (Nat.le_trans (by omega : 11≤p) (Nat.le_mul_of_pos_right _ hx))) g (cutStep cut (by omega) (by decide))
  rw [r,←Nat.mul_assoc]
  have ps := Nat.mul_pos hs (by omega : 0<p)
  exact ih y ym ps (extend cover (fun t h _ => cover t h) hp)
    ⟨inc 1 (by decide) bd.1,fun x hx => inc _ (by omega) (bd.2 x hx)⟩
    (by unfold D;omega) (by omega) yy f



def Future (s k : Nat) := ∀ p, IsPrime p → k≤p → Goal (s*p) p
def checkEnd (s b c k : Nat) : Bool :=
 decide (c/k+2 ≤ D*s ∧ b^22 ≤ k*(D*s-(c/k+2))^22)
theorem tail {s d b k} (hs : 1≤s) (h : Cover s d) (big : Big d b)
 (hk : 11≤k) (z : checkEnd s b (max b (D*F d 1)) k) : Future s k := by
 intro p hp l
 have c : Cut s b (max b (D*F d 1)) k := by unfold Cut; unfold checkEnd at z; exact of_decide_eq_true z
 have g := cutStep c l (by omega)
 have ps := Nat.mul_pos hs (by omega : 0<p)
 apply autoGoal ps (extend h (fun t a _ => h t a) hp) (b:=D*(s*p)-1) _ (by unfold D;omega) (by omega)
 constructor
 · apply step (big _ (by rw [Nat.mul_one];omega)) _ g
   unfold B; rw [Nat.one_pow,Nat.mul_one];exact Nat.pow_le_pow_left (Nat.le_max_right ..) _
 · intro x hx
   exact step (big _ (Nat.le_trans (by omega : 11≤p) (Nat.le_mul_of_pos_right _ (by omega : 0<x))))
     (bmono (big _ hx) (Nat.le_max_left ..)) g

def rest (p : Nat) (d : List Nat) := d.filter (fun x => x%p != 0)
theorem lowRest (p x : Nat) (d : List Nat) : F (rest p d) x ≤ F d x := by
 unfold rest
 induction d with
 | nil => exact Nat.le_refl _
 | cons t d ih => rw [List.filter_cons]; split <;> simp only [F] <;> omega

def avoid (k : Nat) : Bool := k%2==0 || k%3==0 || k%5==0 || k%7==0
theorem avoidPrime {k} (h : 11≤k) (p : IsPrime k) : avoid k=false := by
 have u (q : Nat) (a : 2≤q) (b : q≤7) : k%q ≠ 0 := by
  intro e
  rcases p.2 q (Nat.dvd_of_mod_eq_zero e) with t|t <;> omega
 simp [avoid,u 2 (by decide) (by decide),u 3 (by decide) (by decide),
   u 5 (by decide) (by decide),u 7 (by decide) (by decide)]

inductive Cert where
| stop
| skip (t : Cert)
| node (z : Nat) (left right : Cert)
open Cert
def test (s : Nat) (d : List Nat) (b k : Nat) : Cert → Bool
| stop => checkEnd s b (max b (D*F d 1)) k
| skip t => avoid k && test s d b (k+1) t
| node z l r =>
 let f := ext k (rest k d) d
 decide (b≤z ∧ b^22*k^21≤(z-b)^22) &&
 (s*k≤798 || F f 1 < s*k) && test (s*k) f z k l && test s d b (k+1) r

theorem verified {s d b k t} (hs : 1≤s) (h : Cover s d) (big : Big d b)
 (hk : 11≤k) (z : test s d b k t) : Future s k := by
 induction t generalizing s d b k with
 | stop => exact tail hs h big hk z
 | skip t ih =>
  simp only [test,Bool.and_eq_true] at z
  intro p hp l
  have g : k+1≤p := by
   by_cases e : k=p
   · subst p; have := avoidPrime hk hp; simp_all
   omega
  exact ih hs h big (by omega) z.2 _ hp g
 | node v t u it iu =>
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at z
  intro p hp l
  by_cases e : k=p
  · subst p
    have g := extend h (u:=rest k d) (fun x hx a => List.mem_filter.mpr ⟨h x hx,by
     simp [show x%k≠0 from fun r => a (Nat.dvd_of_mod_eq_zero r)]⟩) hp
    have pos := Nat.mul_pos hs (by omega : 0<k)
    have new : Big (ext k (rest k d) d) v := by
     intro x hx
     have a : B (rest k d) b x := Nat.le_trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (lowRest k x d)) _) (big x hx)
     exact step (big _ (Nat.le_trans hx (Nat.le_mul_of_pos_left _ (by omega : 0<k)))) a z.1.1.1
    have f := it pos g new hk z.1.2
    intro m hm hr
    by_cases em : m=1
    · subst m; rw [Nat.mul_one]; intro hg; exact Nat.lt_of_le_of_lt (upper pos g) (z.1.1.2.resolve_left (by omega))
    obtain ⟨q,y,hq,lq,eq,rq⟩ := least (by omega : 2≤m) hr
    rw [eq,←Nat.mul_assoc]
    exact f q hq lq _ (by by_cases a : y=0 <;> simp_all <;> omega) rq
  · exact iu hs h big (by omega) z.2 _ hp (by omega)


def peak (l r : Nat) : Nat :=
 if l/10 < r/10 then max (P r) (9*max 1 (peak (max 1 (l/10)) (r/10-1))) else P r
termination_by r
decreasing_by omega



theorem peakBound {l y r : Nat} (a : l≤y) (b : y≤r) : P y≤peak l r := by
 induction r using Nat.strongRecOn generalizing l y with
 | ind r ih =>
  have same (eq : y/10=r/10) : P y ≤ P r := by
   rw [P]; conv => rhs; rw [P]
   split <;> split <;> try omega
   rw [eq]; exact Nat.mul_le_mul_left _ (by omega)
  rw [peak]
  split
  · by_cases e : y/10=r/10
    · exact Nat.le_trans (same e) (Nat.le_max_left ..)
    apply Nat.le_trans _ (Nat.le_max_right ..)
    rw [P]; split
    · omega
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) (Nat.le_trans (ih (r/10-1) (by omega)
      (y:=y/10) (l:=max 1 (l/10)) (by omega) (by omega)) (Nat.le_max_right ..))
  · exact same (by omega)

theorem peel (y k : Nat) (a : 10^k ≤ y) : P y ≤ P (y/10^k)*9^k := by
 induction k generalizing y with
 | zero => simp
 | succ k ih =>
  rw [Nat.pow_succ',← Nat.div_div_eq_div_mul,Nat.pow_succ,←Nat.mul_assoc]
  rw [Nat.pow_succ] at a
  have h := Nat.pow_pos (a:=10) (n:=k) (by decide)
  rw [P,ite_eq_right (by omega)]
  exact Nat.mul_le_mul (ih _ (by omega)) (by omega)

def Q (h r : Nat) : List Nat → Nat
| [] => 0
| t::d => peak (t*h) (t*(h+1)-1) * (t*r%10) + Q h r d

theorem qbound {h k x : Nat} (hl : 10≤h) (lo : 10*h*10^k≤x)
 (hi : x<10*(h+1)*10^k) (d : List Nat) : F d x ≤ Q h (x%10) d * 9^k := by
 induction d with
 | nil => simp [F,Q]
 | cons t d ih =>
  rw [F,Q,Nat.add_mul]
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
  have g := Nat.le_trans (peel _ k m) (Nat.mul_le_mul_right _ (peakBound L U))
  rw [P,ite_eq_right (by omega),Nat.mul_right_comm _ (t*(x%10)%10)]
  have eq : t*x%10=t*(x%10)%10 := by rw [Nat.mul_mod t x,Nat.mul_mod t (x%10),Nat.mod_mod]
  rw [eq]; exact Nat.mul_le_mul_right _ g


def all (p : Nat → Bool) : Nat → Bool
| 0 => true
| n+1 => p n && all p n
theorem each {p n} (h : all p n = true) {i : Nat} (l : i<n) : p i=true := by
 induction n with
 | zero => omega
 | succ n ih =>
  simp only [all,Bool.and_eq_true] at h
  by_cases e : i=n
  · exact e ▸ h.1
  exact ih h.2 (by omega)

def pref (d : List Nat) (b : Nat) : Bool :=
 all (fun h => all (fun r => decide ((D*Q (10+h) r d)^22≤b^22*(10*(10+h))^21)) 10) 90




theorem decLen (x : Nat) (hx : 100≤x) :
 ∃ k h : Nat, 10≤h ∧ h<100 ∧ 10*h*10^k≤x ∧ x<10*(h+1)*10^k := by
 induction x using Nat.strongRecOn with
 | ind x ih =>
  by_cases t : x<1000
  · exact ⟨0,x/10,by omega,by omega,by simp;omega,by simp;omega⟩
  obtain ⟨k,h,a,b,l,u⟩ := ih (x/10) (by omega) (by omega)
  exact ⟨k+1,h,a,b,by rw [Nat.pow_succ,←Nat.mul_assoc]; omega,
    by rw [Nat.pow_succ,←Nat.mul_assoc]; omega⟩
def small (d : List Nat) (b v : Nat) :=
 all (fun x => decide ((D*F d (x+v))^22≤b^22*(x+v)^21)) (100-v)
theorem prefBound {d b v} (h : pref d b) (g : small d b v) (x : Nat) (l : v≤x) : B d b x := by
 by_cases e : x<100
 · have t := each g (i:=x-v) (by omega)
   simp only [Nat.sub_add_cancel l,decide_eq_true_eq] at t
   exact t
 obtain ⟨k,y,hy,u,a,c⟩ := decLen x (by omega)
 have r := each (each h (i:=y-10) (by omega)) (i:=x%10) (by omega)
 simp only [Nat.add_sub_of_le hy,decide_eq_true_eq] at r
 have j := Nat.pow_le_pow_left (Nat.mul_le_mul_left D (qbound hy a c d)) 22
 rw [←Nat.mul_assoc,Nat.mul_pow (D*_),Nat.pow_right_comm 9] at j
 have t := Nat.mul_le_mul r (Nat.pow_le_pow_left (show 9^22≤10^21 by decide) k)
 rw [Nat.mul_assoc,Nat.pow_right_comm 10 21,←Nat.mul_pow (10*y)] at t
 exact Nat.le_trans j (Nat.le_trans t (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a _)))


theorem accept (s : Nat) (d : List Nat) (b : Nat) (t : Cert)
 (hs : 1≤s) (z : s≤798 ∨ F d 1<s) (v : test s d b 11 t)
 (h : Cover s d) (g : Big d b) : Goal s 11 := by
 intro m hm r
 by_cases em : m=1
 · subst m; rw [Nat.mul_one]; intro l; exact Nat.lt_of_le_of_lt (upper hs h) (z.resolve_left (by omega))
 obtain ⟨p,y,hp,l,e,f⟩ := least (by omega : 2≤m) r
 have hy : 1≤y := by by_cases a : y=0 <;> simp_all <;> omega
 rw [e,←Nat.mul_assoc]
 exact verified hs h g (by decide) v p hp l y hy f

theorem both (d : List Nat) (b c : Nat) (l : c≤b) (p : pref d c)
 (q : small d c 11) (r : small d b 1) : Bound d b ∧ Big d c := by
 refine ⟨?_,prefBound p q⟩
 apply prefBound _ r
 unfold pref at *
 have aux (f : Nat → Bool) (n : Nat) (h : ∀ i, i<n → f i) : all f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [all,h _ (by omega),ih (fun i t => h i (by omega))];rfl
 apply aux; intro i hi; apply aux; intro j hj
 have e := each (each p hi) hj
 simp only [decide_eq_true_eq] at *
 exact Nat.le_trans e (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left l _))
end DigProd
