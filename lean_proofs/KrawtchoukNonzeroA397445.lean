import KrawtchoukA397445
import SRSTriangleA384704
namespace Krawtchouk
set_option maxHeartbeats 3000000


/- In the square-free polynomial ring each column acts on coefficients by
   I+D. The inverse series has signed factorial weights. The full moment
   survives modulo 2^n when n is a power of two. See the Round 5 report. -/
abbrev Mat := Nat → Nat → Int
abbrev FunL := List Nat → Int
def pre (x : Nat) (F : FunL) : FunL := fun r => F (x::r)
def D (f : Nat → Int) (F : FunL) : FunL
| [] => 0
| x::l => f x * F l + D f (pre x F) l
def plus (f : Nat → Int) (F : FunL) : FunL := fun l => F l + D f F l
def P (M : Mat) : List Nat → FunL
| [] => fun l => if l=[] then 1 else 0
| j::c => plus (fun x => M x j) (P M c)
theorem lin (f : Nat → Int) (F G : FunL) (a : Int) (l : List Nat) :
 D f (fun r => a*F r + G r) l = a*D f F l+D f G l := by
 induction l generalizing F G with
 | nil => simp [D]
 | cons x l ih =>
  simp only [D]
  rw [show pre x (fun r => a*F r+G r)=(fun r=>a*pre x F r+pre x G r) by rfl,ih]
  grind
theorem commute (f g : Nat → Int) (F : FunL) (l : List Nat) :
 D f (D g F) l = D g (D f F) l := by
 induction l generalizing F with
 | nil => rfl
 | cons x l ih =>
  simp only [D]
  have e (b : Nat → Int) : pre x (D b F) = fun r => b x * F r + D b (pre x F) r := by
   funext r; rfl
  rw [e,e,lin,lin,ih]; grind
theorem addD (f : Nat → Int) (F G : FunL) (l : List Nat) :
 D f (fun r => F r+G r) l = D f F l+D f G l := by simpa using lin f F G 1 l
theorem plusComm (f g : Nat → Int) (F : FunL) :
 plus f (plus g F) = plus g (plus f F) := by
 funext l; unfold plus
 rw [addD f F (D g F),addD g F (D f F),commute]; grind

def spread (w f : Nat → Int) (F : FunL) : FunL
| [] => w 0 * F []
| x::l => f x * spread (fun i => w (i+1)) f F l + spread w f (pre x F) l

theorem spLin (w f : Nat → Int) (F G : FunL) (a : Int) (l : List Nat) :
 spread w f (fun r => a*F r+G r) l = a*spread w f F l + spread w f G l := by
 induction l generalizing w F G with
 | nil => simp [spread]; grind
 | cons x l ih =>
  simp only [spread]; rw [ih]
  rw [show pre x (fun r => a*F r+G r)=(fun r => a*pre x F r+pre x G r) by rfl,ih]; grind

theorem spComm (w f g : Nat → Int) (F : FunL) (l : List Nat) :
 D g (spread w f F) l = spread w f (D g F) l := by
 induction l generalizing w F with
 | nil => simp [D,spread]
 | cons x l ih =>
  simp only [D,spread]
  rw [show pre x (spread w f F)=(fun r => f x*spread (fun i=>w (i+1)) f F r+spread w f (pre x F) r) by
       funext r; rfl,
      show pre x (D g F)=(fun r => g x*F r+D g (pre x F) r) by funext r; rfl,
      lin,spLin,ih,ih]; grind



def sf : Nat → Int
| 0 => 1
| n+1 => -(n+1:Int)*sf n

theorem invAux (s : Nat) (f : Nat → Int) (F : FunL) (l : List Nat) :
 spread (fun i => sf (s+i+1)) f (plus f F) l =
  -(s+1:Int)*spread (fun i => sf (s+i)) f F l := by
 induction l generalizing s F with
 | nil => simp [spread,plus,D,sf,Int.mul_assoc]
 | cons x l ih =>
  simp only [spread]
  have h : pre x (plus f F) = fun r => f x * F r + plus f (pre x F) r := by
   funext r; simp [pre,plus,D]; grind
  rw [h,spLin,ih s (pre x F)]
  have e : (fun i => sf (s+(i+1)+1))=(fun i => sf (s+1+i+1)) := by
   funext i; congr 1; omega
  rw [e,ih (s+1),show (fun i => sf (s+1+i))=(fun i => sf (s+(i+1))) by funext i; congr 1; omega]
  simp only [Int.natCast_add,Int.natCast_one]; grind

theorem inv (f : Nat → Int) (F : FunL) : spread sf f (plus f F)=F := by
 funext l
 induction l generalizing F with
 | nil => simp [spread,sf,plus,D]
 | cons x l ih =>
  rw [spread,show pre x (plus f F) = fun r => f x * F r + plus f (pre x F) r by
       funext r; simp [pre,plus,D]; grind,spLin,ih]
  have t := invAux 0 f F l
  simp only [Nat.zero_add] at t
  rw [t]; simp [pre]; grind
theorem invComm (f g : Nat → Int) (F : FunL) :
 plus g (spread sf f F)=spread sf f (plus g F) := by
 funext l; unfold plus
 rw [spComm]
 simpa using (spLin sf f F (D g F) 1 l).symm

def col (M : Mat) (j : Nat) : Nat → Int := fun i => M i j
theorem laplace (M : Mat) (c : List Nat) (x : Nat) (l : List Nat) :
 P M c (x::l)=(c.map (fun j => M x j * spread sf (col M j) (P M c) l)).sum := by
 induction c generalizing l with
 | nil => simp [P]
 | cons j c ih =>
  change plus (col M j) (P M c) (x::l) =
   ((j::c).map (fun b => M x b * spread sf (col M b) (plus (col M j) (P M c)) l)).sum
  rw [List.map_cons,List.sum_cons,inv]
  simp only [←invComm]
  have eq : pre x (P M c) = fun r => (c.map (fun b => M x b * spread sf (col M b) (P M c) r)).sum :=
   funext ih
  have sum (t : List Nat) (F : Nat → FunL) (g : Nat → Int) :
    plus g (fun r => (t.map (fun b => M x b*F b r)).sum) l =
      (t.map (fun b => M x b * plus g (F b) l)).sum := by
    have z (u : List Nat) : D g (fun _ => 0) u=0 := by
     induction u with
     | nil => rfl
     | cons y u hu => rw [D,show pre y (fun _ => 0)=(fun _ => 0) by rfl,hu]; simp
    induction t with
    | nil => simp [plus,z]
    | cons a t ht =>
     simp only [List.map_cons,List.sum_cons,plus] at ht ⊢
     rw [lin]; grind
  rw [←sum c (fun b => spread sf (col M b) (P M c)),←eq]
  simp [plus,D,pre,col]; grind


theorem dSum (f : Nat → Int) (F : FunL) (l : List Nat) (nd : l.Nodup) :
 D f F l=(l.map fun x => f x * F (l.erase x)).sum := by
 induction l generalizing F with
 | nil => rfl
 | cons x l ih =>
  rw [List.nodup_cons] at nd
  rw [D,ih _ nd.2,List.map_cons,List.sum_cons,List.erase_cons_head]
  congr 2
  apply List.map_congr_left
  intro y hy
  have ne : x≠y := by grind
  simp [ne,pre]

theorem fullP (M : Mat) (c l : List Nat) (nd : l.Nodup) (ge : c.length ≤ l.length) :
 P M c l = if c.length=l.length then permOn M l c else 0 := by
 induction c generalizing l with
 | nil => cases l <;> simp [P,permOn]
 | cons j c ih =>
  rw [P,plus,dSum _ _ l nd,ih _ nd (by simp at ge; omega),permOn]
  have ne : c.length ≠ l.length := by simp at ge; omega
  rw [ite_eq_right ne,Int.zero_add]
  split
  · rename_i h
    congr 1; apply List.map_congr_left; intro x hx
    have len := List.length_erase_of_mem hx
    rw [ih _ (nd.erase _) (by simp at h; omega),ite_eq_left (by simp at h; omega)]
  · rename_i h
    have eq : ∀ x ∈ l, (fun i => M i j) x * P M c (l.erase x)=0 := by
     intro x hx
     have len := List.length_erase_of_mem hx
     simp only [List.length_cons] at h ge
     rw [ih _ (nd.erase _) (by omega),ite_eq_right (by omega),Int.mul_zero]
    have zero (t : List Nat) (g : Nat → Int) (hg : ∀ x ∈ t,g x=0) : (t.map g).sum=0 := by
     induction t with
     | nil => rfl
     | cons a t ht => rw [List.map_cons,List.sum_cons,hg a (by simp),ht (by grind),Int.zero_add]
    exact zero l _ eq

def Exact (v : Int) (n : Nat) := ∃ z : Int, v=2^n*(2*z+1)
theorem sfPair (s : Nat) : ∃ z : Int, sf (2*s)=2^s*sf s*(2*z+1) := by
 induction s with
 | zero => exact ⟨0,rfl⟩
 | succ s ih =>
  obtain ⟨z,hz⟩ := ih
  refine ⟨-((s:Int)+1)*(2*z+1)+z,?_⟩
  rw [show 2*(s+1)=2*s+1+1 by omega,sf,sf,hz,sf,Int.pow_succ]
  grind

theorem facAux (h s : Nat) (lt : s < 2^h) :
 ∃ z : Int, (2:Int)^h*sf s=2^s*z ∧ (s+1=2^h ↔ z%2=1) := by
 induction h generalizing s with
 | zero =>
  have : s=0 := by simp at lt; omega
  subst s; exact ⟨1,rfl,by decide⟩
 | succ h ih =>
  rw [Nat.pow_succ] at lt
  let u := s/2
  obtain ⟨a,ha,oa⟩ := ih u (by unfold u; omega)
  obtain ⟨b,hb⟩ := sfPair u
  rcases (show s=2*u ∨ s=2*u+1 by unfold u; omega) with e|e
  · rw [e,hb]
    refine ⟨2*a*(2*b+1),?_,by rw [Nat.pow_succ,Int.mul_emod]; simp; omega⟩
    rw [Int.pow_succ,Nat.mul_comm 2 u,Int.pow_mul,show ((2:Int)^u)^2=(2:Int)^u*(2:Int)^u by grind]
    have := congrArg (fun t => t*2^u*(2*b+1)) ha
    grind
  · rw [e,sf,hb]
    refine ⟨-((2*u:Int)+1)*a*(2*b+1),?_,?_⟩
    · rw [Int.pow_succ,Int.pow_succ _ (2*u),Nat.mul_comm 2 u,Int.pow_mul,show ((2:Int)^u)^2=(2:Int)^u*(2:Int)^u by grind]
      have := congrArg (fun t => t*2^u*(2*b+1)*((2*u:Int)+1)) ha
      grind
    · rw [Nat.pow_succ]; have ob : (2*b+1)%2=1 := by omega
      rw [Int.mul_emod,ob,Int.mul_emod _ a,show (-((2*u:Int)+1))%2=1 by omega]; simp; omega


def wt (M : Mat) (l : List Nat) (j : Nat) := (l.map (fun x => M x j)).prod
def moment (M : Mat) (c r : List Nat) := (c.map (wt M r)).sum

theorem appendWt (M : Mat) (r l : List Nat) (x j : Nat) :
 wt M (r++x::l) j=wt M (x::r++l) j := by
 simp [wt]; grind

-- All proper blocks disappear modulo 2^len. The induction also covers
-- rectangular injections on fewer than 2^h distinct row labels.
theorem leading (M : Mat) (c : List Nat) (h : Nat)
 (good : ∀ r, (2:Int)^h ∣ moment M c r)
 (r : List Nat) (pos : r≠[]) (bound : r.length ≤ 2^h) :
 (2:Int)^r.length ∣ P M c r - sf (r.length-1)*moment M c r := by
 suffices aux : ∀ n, ∀ t : List Nat, t.length=n → t≠[] → n ≤ 2^h →
    (2:Int)^n ∣ P M c t - sf (n-1)*moment M c t from aux _ r rfl pos bound
 intro n
 induction n using Nat.strongRecOn with
 | ind n ih =>
  intro t et nt bn
  have sub (l : List Nat) (lt : l.length<n) : (2:Int)^l.length ∣ P M c l := by
   by_cases nl : l=[]
   · simp [nl]
   have len : 0<l.length := List.length_pos_iff.mpr nl
   obtain ⟨z,hz,oz⟩ := facAux h (l.length-1) (by omega)
   have even : z%2=0 := by omega
   obtain ⟨y,hy⟩ := good l
   obtain ⟨b,hb⟩ := ih _ lt l rfl nl (by omega)
   refine ⟨b+z/2*y,?_⟩
   have zz : z=2*(z/2) := by omega
   have ep : (2:Int)^l.length=2^(l.length-1)*2 := by
    conv => lhs; rw [show l.length=l.length-1+1 by omega,Int.pow_succ]
   rw [hy] at hb
   have a : sf (l.length-1)*(2^h*y)=2^l.length*(z/2*y) := by
    rw [show sf (l.length-1)*(2^h*y)=(2^h*sf (l.length-1))*y by grind,hz,ep]
    grind
   rw [a] at hb; grind
  have aux (l u v : List Nat) (nu : u≠[]) (len : u.length+l.length+v.length=n) :
   (2:Int)^n ∣
     (c.map (fun j => wt M u j *
        spread (fun i => sf (u.length-1+i)) (col M j) (fun a => P M c (v++a)) l)).sum -
       (if v=[] then sf (n-1)*moment M c (u++l) else 0) := by
   induction l generalizing u v with
   | nil =>
    simp only [spread,List.append_nil,List.length_nil,Nat.add_zero] at *
    have e (b d : Int) : (c.map (fun j => wt M u j*(b*d))).sum=b*moment M c u*d := by
     rw [show (fun j => wt M u j*(b*d))=(fun j => (b*d)*wt M u j) by funext; grind,
         sum_map_mul_left_int]; unfold moment; grind
    rw [e]
    by_cases hv : v=[]
    · subst v; simp at len
      have z : P M c []=1 := by
       suffices ∀ cs, P M cs []=1 from this c
       intro cs
       induction cs with
       | nil => rfl
       | cons j c ih => simp [P,plus,D,ih]
      simp [z,len]
    · have lu := List.length_pos_iff.mpr nu
      have lv := List.length_pos_iff.mpr hv
      obtain ⟨z,hz,oz⟩ := facAux h (u.length-1) (by omega)
      have even : z%2=0 := by omega
      obtain ⟨y,hy⟩ := good u
      obtain ⟨b,hb⟩ := sub v (by omega)
      rw [ite_eq_right hv,Int.sub_zero,hy,hb]
      refine ⟨z/2*y*b,?_⟩
      have en : (2:Int)^n=2^(u.length-1)*2*2^v.length := by
       rw [←Int.pow_succ,←Int.pow_add]; congr 1; omega
      rw [show sf (u.length-1)*(2^h*y)=(2^h*sf (u.length-1))*y by grind,hz,en]
      have : z=2*(z/2) := by omega
      grind
   | cons x l ih =>
    have lu := List.length_pos_iff.mpr nu
    simp only [List.length_cons] at len
    have f := ih (x::u) v (by simp) (by simp; omega)
    have g := ih u (v++[x]) nu (by simp; omega)
    simp only [List.length_cons,Nat.add_sub_cancel,List.cons_append] at f
    have em : moment M c (u++x::l)=moment M c (x::(u++l)) := by
     unfold moment; congr 1; apply List.map_congr_left; intro j _; exact appendWt .. 
    simp only [List.append_eq_nil_iff,List.cons_ne_nil,and_false,ite_false,Int.sub_zero] at g
    rw [em]
    have a : (fun i => sf (u.length-1+(i+1)))=(fun i => sf (u.length+i)) := by
     funext; congr 1; omega
    simp only [spread,Int.mul_add,sum_map_add_int,a]
    have e (j : Nat) (d : Int) : wt M u j*(col M j x*d)=wt M (x::u) j*d := by
     simp [wt,col]; grind
    simp only [e]
    simp only [List.append_assoc,List.singleton_append] at g ⊢
    obtain ⟨b,hb⟩ := f
    obtain ⟨d,hd⟩ := g
    exact ⟨b+d,by rw [Int.mul_add,←hb,←hd]; exact (show ∀ a b c : Int, a+b-c=a-c+b from by intros; omega) _ _ _⟩
  cases t with
  | nil => contradiction
  | cons x l =>
   rw [laplace]
   simpa [wt,Int.mul_one] using aux l [x] [] (by simp) (by simp at et ⊢; omega)





theorem exactP (M : Mat) (c r : List Nat) (h : Nat)
 (good : ∀ l, (2:Int)^h ∣ moment M c l)
 (nr : r.Nodup) (len : r.length=2^h) (lc : c.length=r.length)
 (e : Exact (moment M c r) h) :
 Exact (permOn M r c) (r.length-1) := by
 have pos : 0<r.length := by rw [len]; exact Nat.pow_pos (by decide)
 obtain ⟨y,hy⟩ := leading M c h good r (by intro no; simp [no] at pos) (by omega)
 rw [fullP _ _ _ nr (by omega),ite_eq_left lc] at hy
 obtain ⟨z,hz,oz⟩ := facAux h (r.length-1) (by omega)
 have odd := oz.mp (by omega)
 obtain ⟨b,hb⟩ := e
 rw [hb,show sf (r.length-1)*(2^h*(2*b+1))=2^(r.length-1)*z*(2*b+1) by rw [←hz]; grind] at hy
 have ep : (2:Int)^r.length=2^(r.length-1)*2 := by
  conv => lhs; rw [show r.length=r.length-1+1 by omega,Int.pow_succ]
 rw [ep] at hy
 have : z=2*(z/2)+1 := by omega
 exact ⟨y+z*b+z/2,by grind⟩

def S (f : Nat → Int) (n : Nat) := ((List.range n).map f).sum
theorem stepS (f : Nat → Int) (n : Nat) : S f (n+1)=S f n + f n := by
 simp [S,List.range_succ]
theorem shiftS (f : Nat → Int) (n m : Nat) :
 S f (n+m)=S f n+S (fun j=>f (n+j)) m := by
 induction m with
 | zero => simp [S]
 | succ m ih =>
  rw [←Nat.add_assoc,stepS,ih,stepS _ m]; omega
theorem sumDiff (f g : Nat → Int) (n : Nat) (d : Int)
 (h : ∀ j<n, d ∣ f j-g j) : d ∣ S f n-S g n := by
 induction n with
 | zero => simp [S]
 | succ n ih =>
  obtain ⟨a,ha⟩ := ih (fun j hj => h j (by omega))
  obtain ⟨b,hb⟩ := h n (by omega)
  rw [stepS,stepS g]; exact ⟨a+b,by grind⟩

def Varies (f : Nat → Int) (b e : Nat) :=
 ∀ a j : Nat, j+2^a<b → (2:Int)^(a+e+1) ∣ f (j+2^a)-f j

theorem sumBound (f : Nat → Int) (b e : Nat) (v : Varies f b e)
 (h : Nat) (hb : 2^h ≤ b) :
 (2:Int)^(h+e) ∣ S f (2^h)-2^h*f 0 := by
 induction h with
 | zero => simp [S]
 | succ h ih =>
  rw [Nat.pow_succ,Nat.mul_two] at hb
  obtain ⟨x,hx⟩ := ih (by omega)
  obtain ⟨y,hy⟩ := sumDiff (fun j=>f (2^h+j)) f (2^h) (2^(h+e+1))
    (by intro j hj; rw [Nat.add_comm (2^h) j]; exact v h j (by omega))
  rw [Nat.pow_succ,Nat.mul_two,shiftS,Int.pow_succ,show h+1+e=h+e+1 by omega,Int.pow_succ]
  rw [Int.pow_succ] at hy
  exact ⟨x+y,by grind⟩

theorem sumDiv (f : Nat → Int) (b : Nat) (v : Varies f b 0)
 (h : Nat) (hb : 2^h ≤ b) : (2:Int)^h ∣ S f (2^h) := by
 obtain ⟨a,ha⟩ := sumBound f b 0 v h hb
 exact ⟨a+f 0,by rw [Nat.add_zero] at ha; grind⟩

theorem c0 (l : List Int) : coeff l 0=0 := by cases l <;> rfl
theorem permC (l t : List Int) (e : l.Perm t) (i : Nat) : coeff l i=coeff t i := by
 induction e generalizing i with
 | nil => rfl
 | cons a _ ih =>
  cases i with
  | zero => rfl
  | succ i => rw [coeff,coeff,ih,ih]
 | swap a b t =>
  cases i with
  | zero => rfl
  | succ i =>
   cases i with
   | zero => simp [coeff,c0]
   | succ i => simp only [coeff]; grind
 | trans _ _ ih ig => exact (ih i).trans (ig i)

theorem kStep (N i j : Nat) (hj : j≤N) :
 K (N+1) (i+1) (j+1)-K (N+1) (i+1) j= -2*K N i j := by
 have l : factors (N+1) (j+1)= -1::factors N j := by simp [factors,List.replicate_succ]
 have r : (factors (N+1) j).Perm (1::factors N j) := by
  unfold factors; rw [show N+1-j=N-j+1 by omega,List.replicate_succ]
  exact List.perm_middle
 unfold K; rw [l,permC _ _ r,coeff,coeff]; omega

-- A column displacement 2^a changes every coefficient by a multiple of 2^(a+1).
theorem kVar (N i : Nat) : Varies (K N i) (N+1) 0 := by
 induction i generalizing N with
 | zero =>
  have aux (l : List Int) : coeff l 1=1 := by
   induction l with
   | nil => rfl
   | cons a l ih => rw [coeff,c0]; simp [ih]
  intro a j _; simp [K,aux]
 | succ i ih =>
  intro a j hj
  cases N with
  | zero => have := Nat.pow_pos (a:=2) (n:=a) (by decide); omega
  | succ N =>
   have tel (u : Nat) (hu : j+u≤N+1) :
     K (N+1) (i+1) (j+u)-K (N+1) (i+1) j= -2*S (fun x=>K N i (j+x)) u := by
    induction u with
    | zero => simp [S]
    | succ u hyp =>
     have := kStep N i (j+u) (by omega)
     rw [stepS,←Nat.add_assoc]; specialize hyp (by omega); omega
   have v : Varies (fun x=>K N i (j+x)) (2^a) 0 := by
    intro t x hx; dsimp; rw [←Nat.add_assoc]; exact ih N t (j+x) (by omega)
   obtain ⟨x,hx⟩ := sumDiv _ _ v a (by omega)
   rw [tel _ (by omega),hx,Nat.add_zero,Int.pow_succ]
   exact ⟨-x,by grind⟩



theorem varProd (f g : Nat → Int) (b e : Nat) (hf : Varies f b e) (hg : Varies g b e) :
 Varies (fun j=>f j*g j) b e := by
 intro a j hj
 obtain ⟨x,hx⟩ := hf a j hj
 obtain ⟨y,hy⟩ := hg a j hj
 exact ⟨x*g (j+2^a)+f j*y,by grind⟩
theorem wtVar (N : Nat) (l : List Nat) : Varies (wt (K N) l) (N+1) 0 := by
 induction l with
 | nil => intro a j _; simp [wt]
 | cons i l ih => exact varProd _ _ _ _ (kVar N i) ih

theorem binPair (n i : Nat) :
 binom (2*n) (2*i)%2=binom n i%2 ∧ binom (2*n) (2*i+1)%2=0 ∧
 binom (2*n+1) (2*i)%2=binom n i%2 ∧ binom (2*n+1) (2*i+1)%2=binom n i%2 := by
 induction n generalizing i with
 | zero =>
  cases i with
  | zero => decide
  | succ i =>
   rw [show 2*(i+1)=2*i+1+1 by omega]; simp [binom]
 | succ n ih =>
  have even (i : Nat) : binom (2*(n+1)) (2*i)%2=binom (n+1) i%2 ∧
    binom (2*(n+1)) (2*i+1)%2=0 := by
   rw [show 2*(n+1)=2*n+1+1 by omega]
   have a := ih i
   constructor
   · cases i with
     | zero => simp [binom]
     | succ i =>
      have b := ih i
      rw [show 2*(i+1)=2*i+1+1 by omega] at a ⊢
      rw [binom]; conv => rhs; rw [binom]
      omega
   · rw [binom]; omega
  have t := even i
  refine ⟨t.1,t.2,?_,?_⟩
  · cases i with
    | zero => simp [binom]
    | succ i =>
     have z := even i
     rw [show 2*(i+1)=2*i+1+1 by omega] at t ⊢
     rw [binom]; omega
  · rw [binom]; omega

theorem binOdd (h i : Nat) (hi : i<2^h) : binom (2^h-1) i%2=1 := by
 induction h generalizing i with
 | zero => have : i=0 := by simp at hi; omega
           subst i; decide
 | succ h ih =>
  rw [Nat.pow_succ] at hi ⊢
  let j := i/2
  have := ih j (by unfold j; omega)
  have a := binPair (2^h-1) j
  rw [show 2^h*2-1=2*(2^h-1)+1 by have := Nat.pow_pos (a:=2) (n:=h) (by decide); omega]
  rcases (show i=2*j ∨ i=2*j+1 by unfold j; omega) with e|e <;> rw [e] <;> omega

theorem kOdd (h i : Nat) (hi : i<2^h) : K (2^h-1) i 0%2=1 := by
 have := binOdd h i hi
 simp [K,factors,coeff_replicate_one]; omega

theorem negCoeff (l : List Int) (i : Nat) :
 coeff (l.map (fun x => -x)) (i+1)=(-1:Int)^i * coeff l (i+1) := by
 induction l generalizing i with
 | nil => cases i <;> simp [coeff]
 | cons x l ih =>
  rw [List.map_cons,coeff,coeff,ih]
  cases i with
  | zero => simp [c0]
  | succ i => rw [ih,Int.pow_succ]; grind

theorem mirrorCol (N i j : Nat) (hj : j≤N) :
 K N i (N-j)=(-1:Int)^i * K N i j := by
 unfold K; rw [←negCoeff]
 apply permC
 simp [factors,Nat.sub_sub_self hj]
 exact List.perm_append_comm

theorem wtFlip (N j : Nat) (hj : j≤N) (l : List Nat) :
 wt (K N) l (N-j)=(-1:Int)^l.sum * wt (K N) l j := by
 induction l with
 | nil => simp [wt]
 | cons x l ih =>
  change K N x (N-j)*wt (K N) l (N-j)=(-1:Int)^(x+l.sum)*(K N x j*wt (K N) l j)
  rw [mirrorCol N x j hj,ih,Int.pow_add]; grind



theorem pairS (f : Nat → Int) (m : Nat) :
 S f (2*m)=S (fun j=>f (2*j)) m + S (fun j=>f (2*j+1)) m := by
 induction m with
 | zero => rfl
 | succ m ih =>
  rw [show 2*(m+1)=2*m+1+1 by omega,stepS,stepS,ih,stepS _ m,stepS _ m]; omega

theorem symmetricSum (f : Nat → Int) (h : Nat) (v : Varies f (2^(h+1)) 0)
 (sym : ∀ j<2^(h+1), f (2^(h+1)-1-j)=f j) (odd : f 0%2=1) :
 Exact (S f (2^(h+1))) (h+1) := by
 have even : Varies (fun i=>f (2*i)) (2^h) 1 := by
  intro a j hj; dsimp
  rw [Nat.mul_add,Nat.mul_comm 2 (2^a),←Nat.pow_succ]
  exact v (a+1) (2*j) (by rw [Nat.pow_succ,Nat.pow_succ]; omega)
 obtain ⟨z,hz⟩ := sumBound _ _ _ even h (by omega)
 have pos := Nat.pow_pos (a:=2) (n:=h) (by decide)
 have rev : S (fun j=>f (2*j+1)) (2^h)=S (fun j=>f (2*j)) (2^h) := by
  have e := range_map_sub_eq_reverse (2^h-1)
  rw [Nat.sub_add_cancel pos] at e
  unfold S
  conv => rhs; rw [←List.sum_reverse,←List.map_reverse,←e,List.map_map]
  congr 1; apply List.map_congr_left
  intro j hj; rw [List.mem_range] at hj; simp only [Function.comp_apply]
  rw [show 2*(2^h-1-j)=2^(h+1)-1-(2*j+1) by rw [Nat.pow_succ]; omega]
  exact (sym _ (by rw [Nat.pow_succ]; omega)).symm
 rw [Nat.pow_succ,Nat.mul_comm,pairS,rev]
 rw [Int.pow_succ] at hz
 simp only [Nat.mul_zero] at hz
 have : f 0=2*(f 0/2)+1 := by omega
 refine ⟨z+f 0/2,?_⟩; rw [Int.pow_succ]; grind

theorem rangeEven (h : Nat) :
 (-1:Int)^(List.range (2^(h+2))).sum=1 := by
 have aux (n : Nat) : (-1:Int)^(List.range (4*n)).sum=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
   rw [show 4*(n+1)=4*n+1+1+1+1 by omega]
   simp only [List.range_succ,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
   rw [show (List.range (4*n)).sum+4*n+(4*n+1)+(4*n+1+1)+(4*n+1+1+1)=
    (List.range (4*n)).sum+2*(8*n+3) by omega,Int.pow_add,ih,Int.pow_mul]
   simp; generalize 8*n+3=k; induction k with
   | zero => rfl
   | succ k hk => rw [Int.pow_succ,hk]; rfl
 rw [Nat.pow_add,Nat.mul_comm]; exact aux (2^h)

theorem powerValuation (h : Nat) :
 Exact (perm (2^(h+2)) (K (2^(h+2)-1))) (2^(h+2)-1) := by
 let n := 2^(h+2)
 let r := List.range n
 let M := K (n-1)
 have pos : 0<n := Nat.pow_pos (by decide)
 have V (l : List Nat) : Varies (wt M l) n 0 := by
  have a := wtVar (n-1) l
  rwa [Nat.sub_add_cancel pos] at a
 have good (l : List Nat) : (2:Int)^(h+2) ∣ moment M r l :=
  sumDiv _ n (V l) _ (Nat.le_refl _)
 have sym (j : Nat) (hj : j<n) : wt M r (n-1-j)=wt M r j := by
  unfold M; rw [wtFlip _ _ (by omega),show (-1:Int)^r.sum=1 from rangeEven h,Int.one_mul]
 have odd (l : List Nat) (b : ∀ i ∈ l, i<n) : wt M l 0%2=1 := by
  induction l with
  | nil => rfl
  | cons i t ih =>
   change M i 0*wt M t 0%2=1
   rw [Int.mul_emod,show M i 0%2=1 from kOdd _ _ (b i (by simp)),ih (by grind)]; rfl
 have val : Exact (moment M r r) (h+2) :=
  symmetricSum _ (h+1) (V r) sym (odd r (by simp [r]))
 have a := exactP M r r (h+2) good List.nodup_range List.length_range rfl val
 rw [show r.length=n from List.length_range] at a
 exact a

theorem nonzeroPower (h : Nat) : perm (2^(h+2)) (K (2^(h+2)-1)) ≠ 0 := by
 obtain ⟨z,hz⟩ := powerValuation h
 rw [hz]
 exact Int.mul_ne_zero (Int.pow_ne_zero (by decide)) (by omega)





open SRSTriangle (fact fact_pos)
theorem asChoose (n i : Nat) : binom n i=SRSTriangle.choose n i := by
 induction n generalizing i with
 | zero => cases i <;> rfl
 | succ n ih =>
  cases i with
  | zero => rfl
  | succ i => rw [binom,SRSTriangle.choose,ih,ih,Nat.add_comm]

theorem bf (n i : Nat) (hi : i≤n) :
 binom n i*(fact i*fact (n-i))=fact n := by
 rw [asChoose]; exact SRSTriangle.choose_mul_fact _ _ hi

theorem bz (n i : Nat) (hi : n<i) : binom n i=0 := by
 rw [asChoose]; exact SRSTriangle.choose_eq_zero_of_lt hi

theorem rowLawFails : binom 67 4=766480 ∧ K 67 4 4=448288 ∧
 Exact (K 67 4 4) 5 ∧ Exact (binom 67 4) 4 := by
 have evalB (n i v : Nat) (hi : i≤n) (h : v*(fact i*fact (n-i))=fact n) : binom n i=v :=
   Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos i) (fact_pos _)) ((bf n i hi).trans h.symm)
 have b := evalB 67 4 766480 (by decide) (by decide)
 have k : K 67 4 4=448288 := by
  rw [K_eq_binomSum]
  unfold K_binom
  have b0 := evalB 63 0 1 (by decide) (by decide)
  have b1 := evalB 63 1 63 (by decide) (by decide)
  have b2 := evalB 63 2 1953 (by decide) (by decide)
  have b3 := evalB 63 3 39711 (by decide) (by decide)
  have b4 := evalB 63 4 595665 (by decide) (by decide)
  rw [show List.range (4+1)=[0,1,2,3,4] by decide]
  simp only [List.map_cons,List.map_nil,show 67-4=63 by decide,show 4-0=4 by decide,
   show 4-1=3 by decide,show 4-2=2 by decide,show 4-3=1 by decide,show 4-4=0 by decide,b0,b1,b2,b3,b4]
  decide
 rw [k,b]
 exact ⟨rfl,rfl,⟨7004,rfl⟩,⟨23952,rfl⟩⟩

theorem tripleBin (N i j k : Nat) (hi : i≤N) (hj : j≤N) (ki : k≤i) (kj : k≤j) :
 binom N j*binom j k*binom (N-j) (i-k)=binom N i*binom i k*binom (N-i) (j-k) := by




 by_cases over : N-j<i-k
 · rw [bz _ _ over,bz (N-i) (j-k) (by omega)]; simp
 have rule (u v : Nat) (a : u≤N) (d : k≤u) (b : k≤v) (c : v-k≤N-u) :
    binom N u*binom u k*binom (N-u) (v-k)*
      (fact k*fact (u-k)*fact (v-k)*fact (N-u-(v-k)))=fact N := by
  rw [show binom N u*binom u k*binom (N-u) (v-k)*
      (fact k*fact (u-k)*fact (v-k)*fact (N-u-(v-k)))=
      binom N u*((binom u k*(fact k*fact (u-k)))*
      (binom (N-u) (v-k)*(fact (v-k)*fact (N-u-(v-k))))) by grind,
      bf _ _ (by omega),bf _ _ c,bf _ _ a]
 have r := rule i j hi ki kj (by omega)
 rw [show N-i-(j-k)=N-j-(i-k) by omega,Nat.mul_assoc (fact k) (fact (i-k)),
    Nat.mul_comm (fact (i-k)) (fact (j-k)),←Nat.mul_assoc (fact k)] at r
 exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _))
   (fact_pos _)) (fact_pos _)) ((rule j i hj kj ki (by omega)).trans r.symm)



theorem cutSum (f : Nat → Int) (n m : Nat) (h : m≤n) (zero : ∀ i, m≤i → i<n → f i=0) :
 S f n=S f m := by
 induction n with
 | zero => have : m=0 := by omega
           rw [this]
 | succ n ih =>
  by_cases e : m=n+1
  · rw [e]
  rw [stepS,zero n (by omega) (by omega),Int.add_zero]
  exact ih (by omega) (fun i a b => zero i a (by omega))

theorem dual (N i j : Nat) (hi : i≤N) (hj : j≤N) :
 (binom N j:Int)*K N i j=(binom N i:Int)*K N j i := by
 have expand (u v : Nat) (eq : min u v=min i j) :
    K N u v=S (fun k=>(-1:Int)^k*binom v k*binom (N-v) (u-k)) (min i j+1)
      := by
   rw [K_eq_binomSum]; unfold K_binom
   apply cutSum _ _ _ (by omega)
   intro k h _
   rw [bz v k (by omega)]; simp
 rw [expand i j rfl,expand j i (Nat.min_comm ..)]
 unfold S
 rw [←sum_map_mul_left_int,←sum_map_mul_left_int]
 congr 1; apply List.map_congr_left
 intro k hk; rw [List.mem_range] at hk
 have e := congrArg Int.ofNat (tripleBin N i j k hi hj (by omega) (by omega))
 change (↑(binom N j*binom j k*binom (N-j) (i-k)):Int)=↑(binom N i*binom i k*binom (N-i) (j-k)) at e
 simp only [Int.natCast_mul] at e
 grind

theorem extract (M : Mat) (c : List Nat) (j : Nat) (hj : j ∈ c) :
 P M c=plus (col M j) (P M (c.erase j)) := by
 induction c with
 | nil => contradiction
 | cons x c ih =>
  by_cases e : x=j
  · subst x; rw [List.erase_cons_head]; rfl
  rw [List.erase_cons_tail (by simpa using e),P,ih (by grind),P,plusComm]

theorem transposed (M : Mat) (r c : List Nat) (nr : r.Nodup) (nc : c.Nodup)
 (len : r.length=c.length) : permOn M r c=permOn (fun i j=>M j i) c r := by
 induction r generalizing c with
 | nil =>
  have : c=[] := by simpa using len.symm
  subst c; rfl
 | cons x r ih =>
  have a := fullP M c (x::r) nr (by omega)
  rw [ite_eq_left len.symm,laplace] at a
  rw [←a,permOn]; congr 1; apply List.map_congr_left
  intro j hj; simp only [List.nodup_cons] at nr
  have l : r.length=(c.erase j).length := by
   rw [List.length_erase_of_mem hj]; simp at len; omega
  rw [extract M c j hj,inv,fullP _ _ _ nr.2 (by omega),ite_eq_left l.symm,ih _ nr.2 (nc.erase _) l]

theorem scaleCol (M : Mat) (r c : List Nat) (a : Nat → Int) :
 permOn (fun i j => a j*M i j) r c=(c.map a).prod*permOn M r c := by
 induction c generalizing r with
 | nil => simp [permOn]
 | cons j c ih =>
  rw [permOn,permOn,List.map_cons,List.prod_cons,←sum_map_mul_left_int]
  congr 1; apply List.map_congr_left; intro i _
  rw [ih]; grind

theorem congrP (M B : Mat) (r c : List Nat) (e : ∀ i ∈ r, ∀ j ∈ c,M i j=B i j) :
 permOn M r c=permOn B r c := by
 induction c generalizing r with
 | nil => rfl
 | cons j c ih =>
  rw [permOn,permOn]
  congr 1; apply List.map_congr_left; intro i hi
  rw [e i hi j (by simp),ih _ (fun x hx y hy => e x (List.mem_of_mem_erase hx) y (by simp [hy]))]



theorem transfer (a b x y : Int) (ha : a%2=1) (hb : b%2=1)
 (eq : a*x=b*y) (u : Nat) (ey : Exact y u) : Exact x u := by
 obtain ⟨z,rfl⟩ := ey
 have cancel (d : Int) (v : Nat) (e : a*d=2^v*(b*(2*z+1))) : Exact d v := by
  induction v generalizing d with
  | zero =>
   have t := congrArg (fun w : Int=>w%2) e
   dsimp at t
   rw [Int.one_mul,Int.mul_emod,ha,Int.mul_emod b,hb] at t
   have : (2*z+1)%2=1 := by omega
   simp [this] at t
   exact ⟨d/2,by rw [Int.pow_zero]; omega⟩
  | succ v ih =>
   rw [Int.pow_succ] at e
   have div : 2 ∣ a*d := ⟨2^v*(b*(2*z+1)),by grind⟩
   have m := Int.emod_eq_zero_of_dvd div
   rw [Int.mul_emod,ha] at m
   have q : d=2*(d/2) := by omega
   obtain ⟨w,hw⟩ := ih (d/2) (by
    apply Int.eq_of_mul_eq_mul_left (a:=2) (by decide)
    grind)
   exact ⟨w,by rw [Int.pow_succ]; grind⟩
 exact cancel x u (by grind)

theorem oddProduct (f : Nat → Int) (l : List Nat) (h : ∀ i ∈ l,f i%2=1) :
 (l.map f).prod%2=1 := by
 induction l with
 | nil => rfl
 | cons i l ih =>
  rw [List.map_cons,List.prod_cons,Int.mul_emod,h i (by simp),ih (by grind)]
  rfl

-- Stronger than duplication: all choices of 2^h columns, with repetitions.
theorem evenRows (h : Nat) (f : Nat → Nat) (hf : ∀ j<2^h, f j<2^(h+1)) :
 Exact (perm (2^h) (fun i j => K (2^(h+1)-1) (2*i) (f j))) (2^h-1) := by
 let n := 2^h
 let N := 2^(h+1)-1
 let r := List.range n
 let M : Mat := fun i j => K N (f i) (2*j)
 let B : Mat := fun i j => K N (2*i) (f j)
 have len : r.length=n := List.length_range
 have nd : r.Nodup := List.nodup_range
 have V (l : List Nat) : Varies (wt M l) n 1 := by
  intro a j hj
  have e (u : Nat) : wt M l u=wt (K N) (l.map f) (2*u) := by
   simp [wt,M,Function.comp_def]
  rw [e,e,Nat.mul_add,Nat.mul_comm 2 (2^a),←Nat.pow_succ]
  exact wtVar N (l.map f) (a+1) (2*j) (by
   unfold N; unfold n at hj; rw [Nat.pow_succ,Nat.pow_succ]; omega)
 have aux (l : List Nat) : ∃ b : Int, moment M r l=2^h*(wt M l 0+2*b) := by
  obtain ⟨b,hb⟩ := sumBound _ _ _ (V l) h (Nat.le_refl _)
  rw [Int.pow_succ] at hb
  change ∃ b : Int, S (wt M l) (2^h)=_
  exact ⟨b,by grind⟩
 have good (l : List Nat) : (2:Int)^h ∣ moment M r l := by
  obtain ⟨b,hb⟩ := aux l; exact ⟨_,hb⟩
 have fi (i : Nat) (hi : i ∈ r) : f i<2^(h+1) := hf i (List.mem_range.mp hi)
 have ti (i : Nat) (hi : i ∈ r) : 2*i<2^(h+1) := by
  have : i<2^h := List.mem_range.mp hi
  rw [Nat.pow_succ]; omega
 have od : wt M r 0%2=1 := oddProduct _ _ (fun i hi => kOdd _ _ (fi i hi))
 obtain ⟨b,hb⟩ := aux r
 have ex : Exact (moment M r r) h := by
  have : wt M r 0=2*(wt M r 0/2)+1 := by omega
  exact ⟨wt M r 0/2+b,by rw [hb]; congr 1; omega⟩
 have val := exactP M r r h good nd len rfl ex
 rw [len] at val
 let a (j : Nat) := (binom N (f j):Int)
 let d (i : Nat) := (binom N (2*i):Int)
 have oa : (r.map a).prod%2=1 := oddProduct _ _ (by
  intro i hi; have := binOdd _ _ (fi i hi); unfold a N; omega)
 have od' : (r.map d).prod%2=1 := oddProduct _ _ (by
  intro i hi; have := binOdd _ _ (ti i hi); unfold d N; omega)
 apply transfer _ _ (permOn B r r) _ oa od' _ _ val
 rw [←scaleCol,←scaleCol,transposed _ _ _ nd nd rfl]
 apply congrP
 intro i hi j hj
 exact dual N (2*j) (f i) (by have := ti j hj; unfold N; omega)
    (by have := fi i hi; unfold N; omega)
theorem allPowers (k : Nat) :
 perm (2^k) (K (2^k-1)) = 0 ↔ k=1 := by
 cases k with
 | zero => change perm 1 (K 0)=0 ↔ 0=1; rw [a1_eq]; decide
 | succ k =>
  cases k with
  | zero => exact iff_of_true a2_eq rfl
  | succ k => exact iff_of_false (nonzeroPower k) (by omega)

end Krawtchouk
#print axioms Krawtchouk.allPowers
#print axioms Krawtchouk.rowLawFails
#print axioms Krawtchouk.evenRows
#print axioms Krawtchouk.powerValuation
#print axioms Krawtchouk.nonzeroPower


