import Std
set_option maxHeartbeats 2000000
set_option linter.all false
namespace Go
abbrev P := Int × Int
abbrev L := List P
def Adj (x y : P) : Prop :=
 (x.1 = y.1 ∧ (x.2 = y.2+1 ∨ y.2 = x.2+1)) ∨
 (x.2 = y.2 ∧ (x.1 = y.1+1 ∨ y.1 = x.1+1))
def pt (c : Int) (z : P) : P := (z.1+z.2+c,z.1-z.2)
def corner (x y : P) : Prop :=
 (y.1=x.1 ∨ y.1=x.1+1) ∧ (y.2=x.2 ∨ y.2=x.2+1)
theorem diag (x y : P) : Adj (pt 1 x) (pt 0 y) ↔ corner x y := by
 simp [Adj,pt,corner]; omega
theorem symm (x y : P) : Adj x y ↔ Adj y x := by unfold Adj; omega
theorem inj (c : Int) (x y : P) (h : pt c x = pt c y) : x=y := by
 simp [pt] at h; apply Prod.ext <;> omega
theorem diff (x y : P) : pt 0 x ≠ pt 1 y := by simp [pt]; omega

variable {α β : Type}
def uniq [DecidableEq α] : List α → List α
| [] => []
| a::l => if a ∈ uniq l then uniq l else a::uniq l
@[simp] theorem um [DecidableEq α] (x : α) (l : List α) : x ∈ uniq l ↔ x ∈ l := by
 induction l with
 | nil => simp [uniq]
 | cons a l ih => rw [uniq]; split <;> simp_all <;> grind
theorem un [DecidableEq α] (l : List α) : (uniq l).Nodup := by
 induction l with
 | nil => simp [uniq]
 | cons a l ih => rw [uniq]; split <;> simp_all
theorem nm {l : List α} (h : l.Nodup) (f : α → β)
 (hf : ∀ x y, f x = f y → x=y) : (l.map f).Nodup :=
 List.Pairwise.map f (fun x y ne e => ne (hf x y e)) h
theorem na {l r : List α} (hl : l.Nodup) (hr : r.Nodup)
 (h : ∀ a ∈ l, a ∉ r) : (l++r).Nodup :=
 List.nodup_append.mpr ⟨hl,hr,by grind⟩

def box (x y : List Int) := x.flatMap fun i => y.map fun j => (i,j)
@[simp] theorem bm (z : P) (x y : List Int) : z ∈ box x y ↔ z.1 ∈ x ∧ z.2 ∈ y := by
 cases z; simp [box]
@[simp] theorem bl (x y : List Int) : (box x y).length=x.length*y.length := by
 induction x with
 | nil => simp [box]
 | cons a x ih => simp [box] at *; grind
theorem bn (x y : List Int) (hx : x.Nodup) (hy : y.Nodup) : (box x y).Nodup := by
 induction x with
 | nil => simp [box]
 | cons a x ih =>
  rw [List.nodup_cons] at hx
  change ((y.map fun j => (a,j)) ++ box x y).Nodup
  apply na (nm hy _ (by simp)) (ih hx.2)
  simp; grind

def cols (l : L) := uniq (l.map Prod.fst)
def rows (l : L) := uniq (l.map Prod.snd)
def H (l : L) := uniq (l ++ l.map fun z => (z.1+1,z.2))
@[simp] theorem hm (x : P) (l : L) : x ∈ H l ↔ x ∈ l ∨ (x.1-1,x.2) ∈ l := by
 simp [H]; constructor
 · rintro (h|⟨a,b,h,e⟩)
   · exact .inl h
   · obtain rfl := e; simpa using Or.inr (a := (a+1,b) ∈ l) h
 · rintro (h|h)
   · exact .inl h
   · exact .inr ⟨_,_,h,by simp⟩

theorem gap (l : L) (y : Int) (hy : y ∈ rows l) :
 ∃ i : Int, (i,y) ∈ H l ∧ (i,y) ∉ l := by
 simp [rows] at hy
 obtain ⟨i,hi⟩ := hy
 have bound : ∃ b : Int, ∀ z ∈ l, z.1 < b := by
  clear hi
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
   obtain ⟨b,hb⟩ := ih
   exact ⟨max b (a.1+1),by simp; grind⟩
 obtain ⟨b,hb⟩ := bound
 apply Classical.byContradiction
 intro no
 have all (k : Nat) : (i+k,y) ∈ l := by
  induction k with
  | zero => simpa
  | succ k ih =>
   apply Classical.byContradiction; intro h
   exact no ⟨i+(↑(k+1:Nat):Int), (hm _ _).mpr (.inr (by simp [← Int.add_assoc,ih])),h⟩
 have := hb _ (all (b-i).toNat)
 simp at this; omega


theorem growth (l : L) (hl : l.Nodup) : l.length+(rows l).length ≤ (H l).length := by
 classical
 have ex (y : Int) : ∃ i : Int, y ∈ rows l → (i,y) ∈ H l ∧ (i,y) ∉ l := by
  by_cases h : y ∈ rows l
  · obtain ⟨i,hi⟩ := gap l y h; exact ⟨i,fun _ => hi⟩
  · exact ⟨0,by simp [h]⟩
 let f (y : Int) := ((ex y).choose,y)
 have spec (y : Int) (hy : y ∈ rows l) : f y ∈ H l ∧ f y ∉ l := (ex y).choose_spec hy
 have nd : ((rows l).map f ++ l).Nodup := by
  apply na (nm (un _) f (by simp [f])) hl
  intro a h; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h; exact (spec y hy).2
 have sub : (rows l).map f ++ l ⊆ H l := by
  intro a h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h; exact (spec y hy).1
  · simp [h]
 have := nd.length_le_of_subset sub
 simp at this; omega

def expand (l : L) := (H ((H l).map Prod.swap)).map Prod.swap
theorem en (l : L) : (expand l).Nodup := nm (un _) _ (by simp)
theorem em (z : P) (l : L) : z ∈ expand l → ∃ x ∈ l, corner x z := by
 rcases z with ⟨a,b⟩
 simp [expand,corner]
 grind

theorem expandSize (l : L) (hl : l.Nodup) (pos : 0 < l.length) :
 ∃ a : Nat, 2 ≤ a ∧ 4*l.length ≤ a*a ∧ l.length+a+1 ≤ (expand l).length := by
 have h := growth l hl
 have g := growth ((H l).map Prod.swap) (nm (un _) _ (by simp))
 have c : rows ((H l).map Prod.swap) = cols (H l) := by
  simp [rows,cols,Function.comp_def]
 rw [c,List.length_map] at g
 have sub : l ⊆ box (cols l) (rows l) := by
  intro z hz; rw [bm]; simp [cols,rows]; exact ⟨⟨_,hz⟩,⟨_,hz⟩⟩
 have area := hl.length_le_of_subset sub
 rw [bl] at area
 have ce : (cols l).length+1 ≤ (cols (H l)).length := by
  have hit : (0:Int) ∈ rows ((cols l).map fun i => (i,0)) := by
   cases e : cols l with
   | nil => simp [e] at area; simp_all
   | cons => simp [rows]
  obtain ⟨i,hi,hn⟩ := gap _ _ hit
  simp at hi hn
  have nd := List.nodup_cons.mpr (And.intro hn (show (cols l).Nodup from un _))
  apply nd.length_le_of_subset
  intro j hj; simp [cols] at hj hi hn ⊢
  grind
 let x := (cols l).length
 let y := (rows l).length
 change l.length ≤ x*y at area
 have nz : x ≠ 0 ∧ y ≠ 0 := by
  constructor <;> intro e <;> simp [e] at area <;> simp_all
 refine ⟨x+y,by omega,?_,?_⟩
 · rcases Nat.le_total x y with hxy|hxy
   · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hxy
     rw [ht] at area ⊢; grind
   · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hxy
     rw [ht] at area ⊢; grind
 · rw [expand,List.length_map]; unfold x y; omega


def join (e o : L) := e.map (pt 0) ++ o.map (pt 1)
theorem jn {e o : L} (he : e.Nodup) (ho : o.Nodup) : (join e o).Nodup := by
 apply na (nm he _ (inj 0)) (nm ho _ (inj 1))
 intro z hz ht
 obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
 obtain ⟨y,_,eq⟩ := List.mem_map.mp ht
 exact diff _ _ eq.symm
@[simp] theorem jl (e o : L) : (join e o).length=e.length+o.length := by simp [join]
@[simp] theorem je (e o : L) (x : P) : pt 0 x ∈ join e o ↔ x ∈ e := by
 simp only [join,List.mem_append,List.mem_map]
 constructor
 · rintro (⟨y,h,eq⟩|⟨y,h,eq⟩)
   · rwa [←inj 0 _ _ eq]
   · exact False.elim (diff _ _ eq.symm)
 · exact fun h => .inl ⟨x,h,rfl⟩
@[simp] theorem jo (e o : L) (x : P) : pt 1 x ∈ join e o ↔ x ∈ o := by
 simp only [join,List.mem_append,List.mem_map]
 constructor
 · rintro (⟨y,h,eq⟩|⟨y,h,eq⟩)
   · exact False.elim (diff _ _ eq)
   · rwa [←inj 1 _ _ eq]
 · exact fun h => .inr ⟨x,h,rfl⟩
theorem parity (z : P) : ∃ x : P, z=pt 0 x ∨ z=pt 1 x := by
 refine ⟨((z.1+z.2)/2,(z.1-z.2)/2),?_⟩
 rw [Prod.ext_iff,Prod.ext_iff]; simp [pt]; omega

def part (c : Int) (a : L) := uniq ((a.map fun z =>
 ((z.1+z.2)/2,(z.1-z.2)/2)).filter fun x => pt c x ∈ a)
theorem pm (c : Int) (a : L) (x : P) (hc : 0 ≤ c ∧ c ≤ 1) :
 x ∈ part c a ↔ pt c x ∈ a := by
 simp only [part,um,List.mem_filter,decide_eq_true_eq]
 exact ⟨And.right,fun h => ⟨List.mem_map.mpr ⟨_,h,by simp [pt,Prod.ext_iff]; omega⟩,h⟩⟩

def Covers (a b : L) := ∀ x ∈ a, ∀ y, x=y ∨ Adj x y → y ∈ b
def shift (x : P) : P := (x.1-1,x.2-1)
theorem si (x y : P) : shift x=shift y → x=y := by simp [shift,Prod.ext_iff]
theorem coverSizes (e o b : L) (he : e.Nodup) (ho : o.Nodup)
 (h : Covers (join e o) b) :
 e.length + (expand e).length ≤ b.length ∧
 (expand o).length + o.length ≤ b.length ∧
 (expand o).length + (expand e).length ≤ b.length := by
 have one (x : P) (hx : x ∈ (expand e).map shift) : pt 1 x ∈ b := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  obtain ⟨y,hy,cy⟩ := em z e hz
  apply h _ ((je _ _ _).mpr hy) _ (.inr _)
  rw [symm,diag]; simp [corner,shift] at *; omega
 have zero (x : P) (hx : x ∈ expand o) : pt 0 x ∈ b := by
  obtain ⟨y,hy,cy⟩ := em x o hx
  exact h _ ((jo _ _ _).mpr hy) _ (.inr ((diag _ _).mpr cy))
 have count (u v : L) (hu : u.Nodup) (hv : v.Nodup)
     (f : ∀ x ∈ u, pt 0 x ∈ b) (g : ∀ x ∈ v, pt 1 x ∈ b) :
     u.length+v.length ≤ b.length := by
  rw [←jl]; apply (jn hu hv).length_le_of_subset
  intro x hx
  rcases List.mem_append.mp hx with ha|ha <;> obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
  · exact f _ hy
  · exact g _ hy
 have nd := nm (en e) shift si
 refine ⟨?_,count _ _ (en o) ho zero (fun x hx => h _ ((jo _ _ _).mpr hx) _ (.inl rfl)),?_⟩
 · simpa using count _ _ he nd (fun x hx => h _ ((je _ _ _).mpr hx) _ (.inl rfl)) one
 · simpa using count _ _ (en o) nd zero one


theorem balanced (e o a b : Nat) (ha : 4*e ≤ a*a) (hb : 4*o ≤ b*b)
 (d : a ≤ b+2) (d' : b ≤ a+2) : 8*(e+o) ≤ (a+b)*(a+b)+4 := by
 have : a=b ∨ a=b+1 ∨ a=b+2 ∨ b=a+1 ∨ b=a+2 := by omega
 rcases this with h|h|h|h|h <;> subst_vars <;> grind
theorem numeric (e o a p : Nat) (ha : 4*e ≤ a*a) (la : 2 ≤ a)
 (s : a+2 ≤ p) (h : e+a+1 ≤ o+p) (hb : 4*o ≤ (p-a-2)*(p-a-2))
 (le : o ≤ e) : 4 ≤ p ∧ 8*(e+o) ≤ (p-2)*(p-2)+4 := by
 let b := p-a-2
 have eq : p = a+b+2 := by unfold b; omega
 change 4*o ≤ b*b at hb
 have aux (u v : Nat) (hu : 4*e ≤ u*u) (hv : 4*o ≤ v*v)
     (d : u ≤ v+2) (d' : v ≤ u+2) (l : u+v ≤ p-2) :
     4 ≤ p ∧ 8*(e+o) ≤ (p-2)*(p-2)+4 := by
  have := balanced _ _ _ _ hu hv d d'
  have := Nat.mul_le_mul l l
  omega
 by_cases c : a ≤ b+2
 · by_cases f : b ≤ a+2
   · exact aux a b ha hb c f (by omega)
   · exact aux a a ha (by omega) (by omega) (by omega) (by omega)
 · exact aux (b+2) b (by grind) hb (by omega) (by omega) (by omega)

theorem ordered (e o : L) (he : e.Nodup) (ho : o.Nodup) (p : Nat)
 (pos : 0 < e.length) (le : o.length ≤ e.length)
 (h : (expand e).length ≤ o.length+p)
 (g : (expand e).length+(expand o).length ≤ e.length+o.length+p) :
 4 ≤ p ∧ 8*(e.length+o.length) ≤ (p-2)*(p-2)+4 := by
 obtain ⟨a,la,ha,ea⟩ := expandSize _ he pos
 by_cases c : 0 < o.length
 · obtain ⟨b,lb,hb,eb⟩ := expandSize _ ho c
   have l : b ≤ p-a-2 := by omega
   have := Nat.mul_le_mul l l
   exact numeric _ _ a _ ha la (by omega) (by omega) (by omega) le
 · exact numeric _ _ a _ ha la (by omega) (by omega) (by omega) le

theorem lower (a b : L) (nd : a.Nodup) (pos : 0 < a.length) (h : Covers a b)
 (p : Nat) (sz : b.length=a.length+p) :
 4 ≤ p ∧ 8*a.length ≤ (p-2)*(p-2)+4 := by
 let e := part 0 a
 let o := part 1 a
 have he : e.Nodup := un _
 have ho : o.Nodup := un _
 have same (z : P) : z ∈ join e o ↔ z ∈ a := by
  obtain ⟨x,rfl|rfl⟩ := parity z
  · rw [je]; exact pm _ _ _ (by decide)
  · rw [jo]; exact pm _ _ _ (by decide)
 have len : a.length=e.length+o.length := by
  have l := nd.length_le_of_subset (show a ⊆ join e o from fun {_} hx => (same _).mpr hx)
  have r := (jn he ho).length_le_of_subset (show join e o ⊆ a from fun {_} hx => (same _).mp hx)
  rw [jl] at l r; omega
 obtain ⟨u,v,w⟩ := coverSizes e o b he ho (fun x hx => h x ((same _).mp hx))
 rw [len]
 rcases Nat.le_total o.length e.length with le|le
 · exact ordered _ _ he ho p (by omega) le (by omega) (by omega)
 · rw [Nat.add_comm e.length]
   exact ordered _ _ ho he p (by omega) le (by omega) (by omega)

def seg (w : Nat) := (List.range w).map Int.ofNat
@[simp] theorem sm (i : Int) (w : Nat) : i ∈ seg w ↔ 0 ≤ i ∧ i < w := by
 simp [seg]; constructor
 · rintro ⟨j,h,rfl⟩; omega
 · intro h; exact ⟨i.toNat,by omega,by omega⟩
theorem sn (w : Nat) : (seg w).Nodup := nm List.nodup_range _ (fun _ _ h => Int.ofNat.inj h)
def tile (w h t : Nat) := box (seg w) (seg h) ++ box (seg t) [↑h]
@[simp] theorem tm (z : P) (w h t : Nat) : z ∈ tile w h t ↔
 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ ((z.1<w ∧ z.2<h) ∨ (z.1<t ∧ z.2=h)) := by
 simp [tile]; omega
theorem tn (w h t : Nat) : (tile w h t).Nodup := by
 apply na (bn _ _ (sn _) (sn _)) (bn _ _ (sn _) (by simp))
 simp; intros; omega
@[simp] theorem tl (w h t : Nat) : (tile w h t).length=w*h+t := by
 simp [tile,show ∀ n, (seg n).length=n by simp [seg]]
def inc (t : Nat) := if t=0 then 0 else t+1
def wide (w h t : Nat) := tile (w+1) (h+1) (inc t)
theorem wm {w h t : Nat} (ht : t ≤ w) (x y : P) (hx : x ∈ tile w h t)
 (c : corner x y) : y ∈ wide w h t := by
 simp [wide,inc,corner] at *; split <;> omega
inductive Path (a : L) : P → Prop
| base : (0,0) ∈ a → Path a (0,0)
| step {x y} : Path a x → y ∈ a → Adj x y → Path a y
def Connected (a : L) := ∀ x ∈ a, Path a x
theorem connect (k : Nat) (e o : L)
 (eo : o ⊆ e) (sq : tile k k 0 ⊆ o)
 (bound : e ⊆ tile (k+1) (k+1) 0) : Connected (join e o) := by
 have reach (z : P) (hz : z ∈ e) : Path (join e o) (pt 0 z) := by
  have aux (n : Nat) (x : P) (hx : x ∈ e) (lt : x.1+x.2 < n) :
    Path (join e o) (pt 0 x) := by
   induction n generalizing x with
   | zero => have := bound hx; simp at this; omega
   | succ n ih =>
    have b := bound hx
    simp at b
    by_cases h : x.1=0 ∧ x.2=0
    · have eq : pt 0 x=(0,0) := by simp [pt,h]
      have := (je e o x).mpr hx
      rw [eq] at this ⊢; exact .base this
    let y : P := (max 0 (x.1-1), max 0 (x.2-1))
    have hy : y ∈ o := sq (by simp [y]; omega)
    have r := ih y (eo hy) (by simp [y]; omega)
    have s := Path.step r ((jo e o y).mpr hy) (by rw [symm,diag]; simp [corner])
    exact .step s ((je e o x).mpr hx) (by rw [diag]; simp [corner,y]; omega)
  exact aux ((z.1+z.2).toNat+1) z hz (by omega)
 intro z hz
 obtain ⟨x,rfl|rfl⟩ := parity z
 · exact reach x ((je _ _ _).mp hz)
 · exact .step (reach x (eo ((jo _ _ _).mp hz))) hz (by rw [symm,diag]; simp [corner])

theorem build (k w h t u v r : Nat) (ht : t ≤ w) (hr : r ≤ u)
 (eo : tile u v r ⊆ tile w h t) (sq : tile k k 0 ⊆ tile u v r)
 (bd : tile w h t ⊆ tile (k+1) (k+1) 0) (ku : k ≤ u) (kv : k ≤ v) :
 ∃ a b : L, a.Nodup ∧ Connected a ∧ Covers a b ∧
 a.length=w*h+t+(u*v+r) ∧ b.length=(u+1)*(v+1)+inc r+((w+1)*(h+1)+inc t) := by
 let e := tile w h t
 let o := tile u v r
 refine ⟨join e o,join (wide u v r) ((wide w h t).map shift),
   jn (tn ..) (tn ..),connect k _ _ eo sq bd,?_,by simp [e,o],by simp [wide]⟩
 have sub (z : P) (hz : z ∈ e) : pt 0 z ∈ join (wide u v r) ((wide w h t).map shift) := by
  have := bd hz; simp [wide] at *; omega
 have sub' (z : P) (hz : z ∈ o) : pt 1 z ∈ join (wide u v r) ((wide w h t).map shift) := by
  rw [jo]
  exact List.mem_map.mpr ⟨(z.1+1,z.2+1),wm ht z _ (eo hz) (by simp [corner]),by simp [shift]⟩
 intro x hx y hy
 rcases hy with rfl|adj
 · obtain ⟨z,rfl|rfl⟩ := parity x
   · exact sub z ((je _ _ _).mp hx)
   · exact sub' z ((jo _ _ _).mp hx)
 obtain ⟨z,rfl|rfl⟩ := parity x <;> obtain ⟨q,rfl|rfl⟩ := parity y
 · simp [Adj,pt] at adj; omega
 · rw [symm,diag] at adj
   rw [jo]
   exact List.mem_map.mpr ⟨(q.1+1,q.2+1),wm ht z _ ((je _ _ _).mp hx)
    (by simp [corner] at *; omega),by simp [shift]⟩
 · rw [diag] at adj
   exact (je _ _ _).mpr (wm hr z q ((jo _ _ _).mp hx) adj)
 · simp [Adj,pt] at adj; omega


theorem upper (n : Nat) (pos : 0 < n) :
 ∃ (a b : L) (p : Nat), a.Nodup ∧ Connected a ∧ Covers a b ∧
 a.length=n ∧ b.length=n+p ∧ 4 ≤ p ∧ (p-3)*(p-3)+4 < 8*n := by
 let k := ((n-1)/2).sqrt
 have l : k*k ≤ (n-1)/2 := Nat.sqrt_le _
 have u : (n-1)/2 < (k+1)*(k+1) := Nat.lt_succ_sqrt _
 have lo : 2*k*k < n := by grind
 have hi : n ≤ 2*k*k+4*k+2 := by grind
 by_cases c0 : n ≤ 2*k*k+k
 · let t := n-(2*k*k)
   have tp : 0 < t := by unfold t; omega
   have te : n = 2*k*k+t := by unfold t; omega
   obtain ⟨a,b,nd,co,cv,la,lb⟩ := build k k k t k k 0 (by omega) (by omega)
     (by intro z hz; simp at hz ⊢; omega) (by intro z hz; simp at hz ⊢; omega)
     (by intro z hz; simp at hz ⊢; omega) (by omega) (by omega)
   simp [inc,Nat.ne_of_gt tp] at lb
   refine ⟨a,b,4*k+3,nd,co,cv,by grind,by grind,by omega,?_⟩
   rw [show 4*k+3-3=4*k+0 by omega]; grind
 by_cases c1 : n ≤ 2*k*k+2*k+1
 · let t := n-(2*k*k+k)
   have tp : 0 < t := by unfold t; omega
   have te : n = 2*k*k+k+t := by unfold t; omega
   obtain ⟨a,b,nd,co,cv,la,lb⟩ := build k (k+1) k t k k 0 (by omega) (by omega)
     (by intro z hz; simp at hz ⊢; omega) (by intro z hz; simp at hz ⊢; omega)
     (by intro z hz; simp at hz ⊢; omega) (by omega) (by omega)
   simp [inc,Nat.ne_of_gt tp] at lb
   refine ⟨a,b,4*k+4,nd,co,cv,by grind,by grind,by omega,?_⟩
   rw [show 4*k+4-3=4*k+1 by omega]; grind
 by_cases c2 : n ≤ 2*k*k+3*k+1
 · let t := n-(2*k*k+2*k+1)
   have tp : 0 < t := by unfold t; omega
   have te : n = 2*k*k+2*k+1+t := by unfold t; omega
   obtain ⟨a,b,nd,co,cv,la,lb⟩ := build k (k+1) (k+1) 0 k k t (by omega) (by omega)
     (by intro z hz; simp at hz ⊢; omega) (by intro z hz; simp at hz ⊢; omega)
     (by intro z hz; simp at hz ⊢; omega) (by omega) (by omega)
   simp [inc,Nat.ne_of_gt tp] at lb
   refine ⟨a,b,4*k+5,nd,co,cv,by grind,by grind,by omega,?_⟩
   rw [show 4*k+5-3=4*k+2 by omega]; grind
 by_cases c3 : n ≤ 2*k*k+4*k+2
 · let t := n-(2*k*k+3*k+1)
   have tp : 0 < t := by unfold t; omega
   have te : n = 2*k*k+3*k+1+t := by unfold t; omega
   obtain ⟨a,b,nd,co,cv,la,lb⟩ := build k (k+1) (k+1) 0 (k+1) k t (by omega) (by omega)
     (by intro z hz; simp at hz ⊢; omega) (by intro z hz; simp at hz ⊢; omega)
     (by intro z hz; simp at hz ⊢; omega) (by omega) (by omega)
   simp [inc,Nat.ne_of_gt tp] at lb
   refine ⟨a,b,4*k+6,nd,co,cv,by grind,by grind,by omega,?_⟩
   rw [show 4*k+6-3=4*k+3 by omega]; grind
 omega


def boundary (a : L) := uniq ((a.flatMap fun x =>
 [(x.1+1,x.2),(x.1-1,x.2),(x.1,x.2+1),(x.1,x.2-1)]).filter fun z => z ∉ a)
theorem vertex (a : L) (z : P) :
 z ∈ boundary a ↔ z ∉ a ∧ ∃ x ∈ a, Adj x z := by
 simp only [boundary,um,List.mem_filter,decide_eq_true_eq,List.mem_flatMap]
 constructor
 · rintro ⟨⟨x,hx,h⟩,hz⟩
   refine ⟨hz,x,hx,?_⟩
   simp [Prod.ext_iff,Adj] at h ⊢; omega
 · rintro ⟨hz,x,hx,h⟩
   refine ⟨⟨x,hx,?_⟩,hz⟩
   simp [Prod.ext_iff,Adj] at h ⊢; omega

theorem allLower (a : L) (nd : a.Nodup) (pos : 0 < a.length) :
 4 ≤ (boundary a).length ∧
 8*a.length ≤ ((boundary a).length-2)*((boundary a).length-2)+4 := by
 apply lower a (a++boundary a) nd pos _ _ (by simp)
 intro x hx y h
 by_cases hy : y ∈ a
 · simp [hy]
 · exact List.mem_append.mpr (.inr ((vertex _ _).mpr ⟨hy,x,hx,h.resolve_left (by grind)⟩))

theorem A261491 (n : Nat) (pos : 1 ≤ n) :
 ∃ p : Nat, 4 ≤ p ∧ (p-3)^2 < 8*n-4 ∧ 8*n-4 ≤ (p-2)^2 ∧
 (∀ a : L, a.Nodup → a.length=n → p ≤ (boundary a).length) ∧
 ∃ a : L, a.Nodup ∧ Connected a ∧ a.length=n ∧ (boundary a).length=p := by
 obtain ⟨a,b,p,nd,co,cv,la,lb,lp,strict⟩ := upper n pos
 have minp (x : L) (nx : x.Nodup) (lx : x.length=n) : p ≤ (boundary x).length := by
  obtain ⟨_,h⟩ := allLower x nx (by omega)
  apply Classical.byContradiction; intro ne
  have u : (boundary x).length-2 ≤ p-3 := by omega
  have := Nat.mul_le_mul u u
  omega
 have eq : (boundary a).length=p := by
  have na' : (a++boundary a).Nodup := na nd (un _) (fun z hz h => ((vertex _ _).mp h).1 hz)
  have sub : a++boundary a ⊆ b := by
   intro z hz
   rcases List.mem_append.mp hz with h|h
   · exact cv _ h _ (.inl rfl)
   · obtain ⟨_,x,hx,adj⟩ := (vertex _ _).mp h
     exact cv _ hx _ (.inr adj)
  have := na'.length_le_of_subset sub
  rw [List.length_append] at this
  have := minp a nd la
  omega
 have h := (allLower a nd (by omega)).2
 rw [eq,la] at h
 exact ⟨p,lp,by rw [Nat.pow_two]; omega,by rw [Nat.pow_two]; omega,minp,a,nd,co,la,eq⟩

def edgePerimeter (n edges : Nat) := 4*n-2*edges
theorem edgeBug : (∀ n e, edgePerimeter n e % 2 = 0) ∧
 edgePerimeter 3 2 = 8 ∧ edgePerimeter 3 2 ≠ 7 ∧
 (7-3:Nat)^2 < 8*3-4 ∧ 8*3-4 ≤ (7-2:Nat)^2 := by
 exact ⟨by unfold edgePerimeter; intros; omega,by decide⟩
-- Count each unordered adjacent pair exactly once in a three-point set.
instance (x y : P) : Decidable (Adj x y) := by unfold Adj; infer_instance
def triple (x y z : P) := edgePerimeter 3
 ((if Adj x y then 1 else 0)+(if Adj y z then 1 else 0)+(if Adj z x then 1 else 0))
theorem edgeMinimumThree :
 (∀ x y z : P, 8 ≤ triple x y z) ∧
 (∃ x y z : P, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ triple x y z=8) := by
 constructor
 · intro x y z
   have nt : ¬(Adj x y ∧ Adj y z ∧ Adj z x) := by unfold Adj; omega
   unfold triple edgePerimeter
   split <;> split <;> split <;> first | omega | grind
 · exact ⟨(0,0),(1,0),(2,0),by decide⟩
end Go
#print axioms Go.edgeMinimumThree
#print axioms Go.vertex
#print axioms Go.edgeBug
#print axioms Go.A261491


