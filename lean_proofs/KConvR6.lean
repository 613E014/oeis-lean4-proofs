import KrawtchoukNonzeroA397445
namespace Krawtchouk.More
set_option maxHeartbeats 3000000
def cv (f g : FunL) : FunL
| [] => f [] * g []
| i::l => cv (pre i f) g l + cv f (pre i g) l
def add (f g : FunL) : FunL := fun l=>f l+g l
def sm (a : Int) (f : FunL) : FunL := fun l=>a*f l
infixl:70 " ⊛ " => cv
theorem comm (f g : FunL) : f ⊛ g=g ⊛ f := by
 funext l;induction l generalizing f g with
 | nil => simp [cv,Int.mul_comm]
 | cons i l ih => rw [cv,cv.eq_2 g f,ih (pre i f),ih f,Int.add_comm]
theorem addL (f g u : FunL) : add f g ⊛ u=add (f ⊛ u) (g ⊛ u) := by
 funext l;induction l generalizing f g u with
 | nil => simp [cv,add,Int.add_mul]
 | cons i l ih =>
   rw [cv,show pre i (add f g)=add (pre i f) (pre i g) by rfl,ih,ih]
   change _=(f ⊛ u) (i::l)+(g ⊛ u) (i::l)
   rw [cv.eq_2 f u,cv.eq_2 g u]; unfold add;omega
theorem smL (a : Int) (f g : FunL) : sm a f ⊛ g=sm a (f ⊛ g) := by
 funext l;induction l generalizing f g with
 | nil => simp [cv,sm,Int.mul_assoc]
 | cons i l ih =>
  rw [cv,show pre i (sm a f)=sm a (pre i f) by rfl,ih,ih]
  change _=a*(f ⊛ g) (i::l)
  rw [cv.eq_2 f g,Int.mul_add];rfl
theorem smR (a : Int) (f g : FunL) : f ⊛ sm a g=sm a (f ⊛ g) := by rw [comm,smL,comm g f]
theorem addR (f g u : FunL) : f ⊛ add g u=add (f ⊛ g) (f ⊛ u) := by rw [comm,addL,comm g f,comm u f]
theorem preCV (i : Nat) (f g : FunL) :
 pre i (f ⊛ g)=add (pre i f ⊛ g) (f ⊛ pre i g) := by funext; rfl
theorem assoc (f g u : FunL) : (f ⊛ g) ⊛ u=f ⊛ (g ⊛ u) := by
 funext l;induction l generalizing f g u with
 | nil => simp [cv,Int.mul_assoc]
 | cons i l ih =>
   rw [cv,cv.eq_2 f (g ⊛ u),preCV,preCV,addL,addR]
   unfold add
   rw [ih,ih,ih];omega

def E (b : Nat) : FunL := fun l => if l.length=b then 1 else 0
def L (f : Nat → Int) : FunL
| [i] => f i
| _ => 0
theorem unit (f : FunL) : E 0 ⊛ f=f := by
 have zz (g : FunL) (l : List Nat) : ((fun _=>0) ⊛ g) l=0 := by
  induction l generalizing g with
  | nil => simp [cv]
  | cons i l ih =>
    rw [cv,show pre i (fun _=>0)=(fun _=>0) by rfl,ih,ih];rfl
 funext l;induction l generalizing f with
 | nil => simp [cv,E]
 | cons i l ih =>
  rw [cv,show pre i (E 0)=(fun _=>0) by funext; simp [pre,E],zz,ih,Int.zero_add];rfl

theorem linear (f : Nat → Int) (g : FunL) : L f ⊛ g=D f g := by
 funext l;induction l generalizing g with
 | nil => simp [D,cv,L]
 | cons i l ih =>
  have t : pre i (L f)=sm (f i) (E 0) := by
   funext r; cases r <;> simp [pre,L,sm,E]
  rw [cv,t,smL,unit,ih,D];rfl

def J (M : Mat) : List Nat → FunL
| [] => E 0
| j::c => D (col M j) (J M c)
theorem concat (M : Mat) (u v : List Nat) : J M (u++v)=J M u ⊛ J M v := by
 induction u with
 | nil => simp [J,unit]
 | cons j u ih =>
  rw [List.cons_append,J,J.eq_2 M j u,←linear,←linear,assoc,ih]

theorem dep (f : Nat → Int) (g v : FunL) (l : List Nat)
 (h : ∀ r : List Nat, r.length+1=l.length → g r=v r) : D f g l=D f v l := by
 induction l generalizing g v with
 | nil => rfl
 | cons i l ih =>
   rw [D,D.eq_2 f v,h l rfl,ih (pre i g) (pre i v)]
   intro r hr;exact h (i::r) (by simp at *;omega)
theorem depZero (f : Nat → Int) (g : FunL) (l : List Nat)
 (h : ∀ r : List Nat, r.length+1=l.length → g r=0) : D f g l=0 := by
 induction l generalizing g with
 | nil => rfl
 | cons i l ih =>
   rw [D,h l rfl,ih (pre i g) (by intro r hr; exact h (i::r) (by simp at *;omega))];simp

theorem degree (M : Mat) (u l : List Nat) (ne : l.length≠u.length) : J M u l=0 := by
 induction u generalizing l with
 | nil => cases l <;> simp_all [J,E]
 | cons j u ih =>
  rw [J];apply depZero;intro r hr;apply ih; simp at ne;omega
theorem over (M : Mat) (u l : List Nat) (lt : u.length<l.length) : P M u l=0 := by
 induction u generalizing l with
 | nil => cases l <;> simp_all [P]
 | cons j u ih =>
  rw [P,plus,ih l (by simp at lt;omega),Int.zero_add];apply depZero;intro r hr;apply ih;simp at lt;omega
theorem same (M : Mat) (u l : List Nat) (eq : u.length=l.length) : J M u l=P M u l := by
 induction u generalizing l with
 | nil => cases l <;> simp_all [P,E,J]
 | cons j u ih =>
  rw [J,P,plus,over M u l (by simp at eq;omega),Int.zero_add]
  apply dep;intro r hr;apply ih;simp at eq;omega
theorem permJ (M : Mat) (u l : List Nat) (nd : l.Nodup) (eq : u.length=l.length) :
 J M u l=permOn M l u := by rw [same _ _ _ eq,fullP _ _ _ nd (by omega),ite_eq_left eq]


def near (f g : FunL) := ∃ t, f=add g (sm 2 t)
theorem nearOf (f g : FunL) (h : ∀ l, ∃ z : Int, f l=g l+2*z) : near f g := by
 refine ⟨fun l=>(f l-g l)/2,?_⟩
 funext l;obtain ⟨z,hz⟩ := h l;simp only [add,sm];omega

theorem sq (f : FunL) (e : f []=0) : ∃ t, f ⊛ f=sm 2 t := by
 refine ⟨fun l=>(f ⊛ f) l/2,?_⟩
 funext l;simp only [sm]
 cases l with
 | nil => simp [cv,e]
 | cons i l => rw [cv,comm f];omega

theorem pairEven {f g w : FunL} (z : w []=0) (a : near f w) (b : near g w) :
 ∃ t, f ⊛ g=sm 2 t := by
 obtain ⟨x,rfl⟩ := a;obtain ⟨y,rfl⟩ := b
 obtain ⟨u,p⟩ := sq w z
 refine ⟨add (add u (w ⊛ y)) (x ⊛ add w (sm 2 y)),?_⟩
 rw [addL,addR,p,smR,smL]
 funext l; simp only [add,sm];omega

theorem replaceOne {f g h w : FunL} (z : w []=0) (a : near f w) (b : near g w) (c : near h w)
 (l : List Nat) : 4 ∣ (f ⊛ (g ⊛ h)) l - (w ⊛ (g ⊛ h)) l := by
 obtain ⟨x,rfl⟩ := a
 obtain ⟨t,ht⟩ := pairEven z b c
 rw [addL,smL,ht,smR 2 x]
 simp only [add,sm];omega
theorem replaceThree {f g h w : FunL} (z : w []=0) (a : near f w) (b : near g w) (c : near h w)
 (l : List Nat) : 4 ∣ (f ⊛ (g ⊛ h)) l - (w ⊛ (w ⊛ w)) l := by
 have d : near w w := nearOf _ _ (fun l=>⟨0,by omega⟩)
 have x := replaceOne z a b c l
 have y := replaceOne z b c d l
 have v := replaceOne z c d d l
 have cyc (a b c : FunL) : a ⊛ (b ⊛ c)= b ⊛ (c ⊛ a) := by rw [comm a,assoc]
 rw [cyc w g h] at x
 rw [cyc w h w] at y
 omega

def idx (i : Nat) : Int := i
def X (b : Nat) := L idx ⊛ E (b-1)
def W (b : Nat) := add (E b) (X b)

theorem dConst (f : Nat→Int) (g : Nat→Int) (l : List Nat) :
 D f (fun t=>g t.length) l=(l.map f).sum*g (l.length-1) := by
 induction l generalizing g with
 | nil => simp [D]
 | cons x l ih =>
  have t : pre x (fun t=>g t.length)=(fun t=>g (t.length+1)) := by rfl
  rw [D,t,ih (fun i=>g (i+1))]
  cases l with
  | nil => simp
  | cons i l => simp;grind

theorem idxSum (l : List Nat) : (l.map idx).sum=(l.sum:Int) := by
 induction l with
 | nil => simp
 | cons i l ih => simp [idx] at *;omega

theorem model (b : Nat) (p : 1≤b) (l : List Nat) :
 W b l=if l.length=b then 1+(l.sum:Int) else 0 := by
 unfold W add X E
 rw [linear,dConst idx (fun n=>if n=b-1 then 1 else 0),idxSum]
 cases l with
 | nil => simp
 | cons x l => simp only [List.length_cons];split <;> split <;> simp_all <;> omega


def Sym (f : FunL) := ∀ l r : List Nat, l.length=r.length → f l=f r
theorem symE (b : Nat) : Sym (E b) := by intro l r h;simp [E,h]
theorem symCV {f g : FunL} (hf : Sym f) (hg : Sym g) : Sym (f ⊛ g) := by
 intro l
 induction l generalizing f g with
 | nil => intros r eq;cases r <;> simp_all
 | cons i l ih =>
  intro r eq
  cases r with
  | nil => simp at eq
  | cons j r =>
   have h (a : FunL) (v : Sym a) : pre i a=pre j a := by funext t; exact v _ _ rfl
   have k (a : FunL) (v : Sym a) : Sym (pre j a) := by
    intro t u p; exact v _ _ (by simp [p])
   rw [cv,cv.eq_2 f g j,h f hf,h g hg,ih (k _ hf) hg r (by simpa using eq),ih hf (k _ hg) r (by simpa using eq)]

theorem switch (a b c d : FunL) : (a ⊛ b) ⊛ (c ⊛ d)=(a ⊛ c) ⊛ (b ⊛ d) := by
 rw [assoc,←assoc b c,comm b c,assoc c b,assoc a c]
theorem doubleX (b : Nat) (hb : 2≤b) : ∃ t, X b ⊛ X b=sm 4 t := by
 obtain ⟨u,h⟩ := sq (L idx) rfl
 obtain ⟨v,g⟩ := sq (E (b-1)) (by simp [E];omega)
 refine ⟨u ⊛ v,?_⟩
 unfold X; rw [switch,h,g,smL,smR];funext l; simp only [sm];omega

theorem singleX (b : Nat) (hb : 2≤b) (l : List Nat) (he : l.sum%2=0) :
 4 ∣ (X b ⊛ (E b ⊛ E b)) l := by
 let Y := E (b-1) ⊛ (E b ⊛ E b)
 have s : Sym Y := symCV (symE _) (symCV (symE _) (symE _))
 let g (n : Nat) := Y (List.range n)
 have eq : Y=(fun t=>g t.length) := by funext t;exact s _ _ (by simp)
 have ev (n : Nat) : 2 ∣ g n := by
  obtain ⟨r,h⟩ := sq (E b) (by simp [E];omega)
  unfold g Y;rw [h,smR];exact ⟨_,rfl⟩
 unfold X;rw [assoc,linear]
 change 4 ∣ D idx Y l
 rw [eq,dConst,idxSum]
 obtain ⟨x,hx⟩ := ev (l.length-1)
 have u : (l.sum:Int)=2*((l.sum:Int)/2) := by omega
 exact ⟨(l.sum:Int)/2*x,by rw [hx];grind⟩

theorem wCube (b : Nat) (hb : 2≤b) (l : List Nat) (he : l.sum%2=0) :
 4 ∣ (W b ⊛ (W b ⊛ W b)) l - (E b ⊛ (E b ⊛ E b)) l := by
 obtain ⟨t,h⟩ := doubleX b hb
 have g := singleX b hb l he
 have cyc (f u v : FunL) : f ⊛ (u ⊛ v)=u ⊛ (v ⊛ f) := by rw [comm f,assoc]
 unfold W
 rw [addL,addL,addR,addR,addR,addR,addR,addR,addR,addR]
 rw [cyc (E b) (X b) (E b),cyc (E b) (E b) (X b),cyc (E b) (X b) (E b),
   cyc (X b) (E b) (X b),cyc (X b) (X b) (E b),cyc (X b) (E b) (X b),h,smR,smR]
 simp only [add,sm];omega



theorem constJ (c : List Nat) : J (fun _ _=> -1) c=sm (sf c.length) (E c.length) := by
 induction c with
 | nil => funext l;simp [J,sm,sf]
 | cons i c ih =>
  rw [J,ih];funext l
  by_cases ne : l.length≠(i::c).length
  · rw [←ih,←J.eq_2,degree _ _ _ ne];simp only [sm,E,ite_eq_right ne,Int.mul_zero]
  have k : l.length=c.length+1 := by simp at ne;assumption
  change D (fun _=> -1) (fun t=>sf c.length*(if t.length=c.length then 1 else 0)) l=_
  have m : (l.map (fun _=> (-1:Int))).sum= -(l.length:Int) := by
   clear k ne
   induction l with
   | nil => simp
   | cons x l h => simp only [List.map_cons,List.sum_cons,h,List.length_cons];omega
  rw [dConst _ (fun n=>sf c.length*(if n=c.length then 1 else 0)),m]
  simp [sm,E,k,sf]

theorem sfB (h : Nat) : Exact (sf (2^h)) (2^h-1) ∧ Exact (sf (3*2^h)) (3*2^h-2) := by
 induction h with
 | zero => exact ⟨⟨-1,by decide⟩,⟨-2,by decide⟩⟩
 | succ h ih =>
  have aux (n k : Nat) (v : Exact (sf n) k) : Exact (sf (2*n)) (n+k) := by
   obtain ⟨x,hx⟩ := sfPair n
   obtain ⟨y,hy⟩ := v
   exact ⟨2*x*y+x+y,by rw [hx,hy,Int.pow_add];grind⟩
  have pos := Nat.pow_pos (a:=2) (n:=h) (by decide)
  rw [Nat.pow_succ',show 3*(2*2^h)=2*(3*2^h) by omega]
  constructor
  · rw [show 2*2^h-1=2^h+(2^h-1) by omega];exact aux _ _ ih.1
  · rw [show 2*(3*2^h)-2=3*2^h+(3*2^h-2) by omega];exact aux _ _ ih.2

theorem cube (h b : Nat) (e : b=2^h) (l : List Nat) (len : l.length=3*b) :
 Exact ((E b ⊛ (E b ⊛ E b)) l) 1 := by
 let c := List.range b
 have t := constJ (c++(c++c))
 rw [concat,concat,constJ,List.length_append,List.length_append,show c.length=b by simp [c],
     show b+(b+b)=3*b by omega,smL,smL,smR,smR,smR] at t
 have w := congrFun t l
 simp only [sm,E,len,ite_true,Int.mul_one] at w
 have u : sf b*(sf b*(sf b*((E b ⊛ (E b ⊛ E b)) l)))=sf (3*b) := w
 have a := sfB h
 rw [←e] at a
 obtain ⟨x,hx⟩ := a.1
 obtain ⟨y,hy⟩ := a.2
 have p : 0<b := by rw [e]; exact Nat.pow_pos (by decide)
 rw [hx,hy,show 3*b-2=(b-1)+((b-1)+((b-1)+1)) by omega,Int.pow_add,Int.pow_add,Int.pow_add] at u
 let v := (2:Int)^(b-1)
 have nv : v ≠ 0 := by unfold v; exact Int.ne_of_gt (Int.pow_pos (by decide))
 have aux (a c : Int) (e : v*a=v*c) : a=c := Int.eq_of_mul_eq_mul_left nv e
 let q := (2:Int)*x+1
 let z := (E b ⊛ (E b ⊛ E b)) l
 have j : q*q*q*z=2^1*(2*y+1) := by
  apply aux;apply aux;apply aux; unfold q v z
  calc
   _ = 2^(b-1)*(2*x+1)*(2^(b-1)*(2*x+1)*(2^(b-1)*(2*x+1)*((E b ⊛ (E b ⊛ E b)) l))) := by ac_rfl
   _ = _ := u
   _ = _ := by ac_rfl
 exact transfer (q*q*q) 1 z (2^1*(2*y+1)) (by
  have hq : q%2=1 := by unfold q;omega
  rw [Int.mul_emod,Int.mul_emod q,hq];decide) (by decide) (by rw [j,Int.one_mul]) 1 ⟨y,rfl⟩


