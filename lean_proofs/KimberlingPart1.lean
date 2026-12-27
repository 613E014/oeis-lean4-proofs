import Std
set_option linter.all false
set_option maxHeartbeats 2000000
namespace Kimberling

theorem least (p : Nat → Prop) (n : Nat) (h : p n) :
 ∃ x, p x ∧ ∀ y, p y → x ≤ y := by
 induction n using Nat.strongRecOn with
 | ind n ih =>
  by_cases b : ∃ y, y<n ∧ p y
  · obtain ⟨y,u,v⟩ := b; exact ih y u v
  · exact ⟨n,h,by intro y hy; exact Nat.le_of_not_lt (fun h => b ⟨y,h,hy⟩)⟩

def Valid (l : List Int) (x : Nat) := 0 < x ∧ (x:Int) ∉ l
theorem mex (l : List Int) :
 ∃ x, Valid l x ∧ x ≤ l.length+1 ∧ ∀ y, Valid l y → x ≤ y := by
 let f (x : Nat) : Int := ↑x+1
 have ex : ∃ i ∈ List.range (l.length+1), f i ∉ l := by
  apply Classical.byContradiction; intro h
  have nd : ((List.range (l.length+1)).map f).Nodup :=
   List.Pairwise.map f (fun a b ne eq => ne (by unfold f at eq; omega)) List.nodup_range
  have sub : (List.range (l.length+1)).map f ⊆ l := by
   intro z hz; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
   exact Classical.byContradiction (fun no => h ⟨i,hi,no⟩)
  have := nd.length_le_of_subset sub; simp at this; omega
 obtain ⟨i,hi,free⟩ := ex
 have v : Valid l (i+1) := ⟨by omega,by simpa [f] using free⟩
 obtain ⟨x,hx,minx⟩ := least _ _ v
 have := minx _ v; rw [List.mem_range] at hi
 exact ⟨x,hx,by omega,minx⟩

abbrev Entry := Nat × Int
def forbidden (x : Nat) (l : List Entry) :=
 (l.map fun z => (z.1:Int)) ++ (l.map fun z => (x:Int)+z.2)
noncomputable def next (x : Nat) (l : List Entry) : Entry :=
 let y := (mex (forbidden x l)).choose
 (y,(y:Int)-x)
noncomputable def seq (s : Nat) (e : Int) (n : Nat) : Entry :=
 match n with
 | 0 => (s,e)
 | k+1 => next (seq s e k).1 ((List.range (k+1)).attach.map fun i =>
      seq s e i.val)
termination_by n
decreasing_by
 · omega
 · exact List.mem_range.mp i.property

variable (s : Nat) (e : Int)
def Rule (a : Nat → Nat) (d : Nat → Int) (k : Nat) :=
 0 < a (k+1) ∧ a (k+1) ≤ 2*(k+1)+1 ∧ d (k+1)=(a (k+1):Int)-a k ∧
 (∀ i ≤ k, a i ≠ a (k+1) ∧ d i ≠ d (k+1)) ∧
 ∀ m : Nat, 0 < m → m < a (k+1) → (∃ i ≤ k, a i=m) ∨ (∃ i ≤ k, d i=(m:Int)-a k)
noncomputable def A (n : Nat) := (seq s e n).1
noncomputable def D (n : Nat) := (seq s e n).2
theorem greedy (k : Nat) : Rule (A s e) (D s e) k := by
 have eq : seq s e (k+1) = next (A s e k) ((List.range (k+1)).map (seq s e)) := by
  rw [seq,List.attach_map_val]; rfl
 let l := forbidden (A s e k) ((List.range (k+1)).map (seq s e))
 have mem (m : Nat) : (m:Int) ∈ l ↔ (∃ i ≤ k, A s e i=m) ∨ (∃ i ≤ k, D s e i=(m:Int)-A s e k) := by
  simp [l,forbidden,A,D,Function.comp_def,Nat.lt_succ_iff]; grind
 obtain ⟨⟨h1,h2⟩,h3,h4⟩ := (mex l).choose_spec
 have y : A s e (k+1)=(mex l).choose := by unfold A; rw [eq]; rfl
 have d : D s e (k+1)=(A s e (k+1):Int)-A s e k := by rw [y]; unfold D; rw [eq]; rfl
 have len : l.length=k+1+(k+1) := by simp [l,forbidden]
 rw [←y] at h1 h2 h3 h4
 refine ⟨h1,by omega,d,?_,?_⟩
 · intro i hi
   exact ⟨fun h => h2 ((mem _).mpr (.inl ⟨i,hi,h⟩)),
     fun h => h2 ((mem _).mpr (.inr ⟨i,hi,h.trans d⟩))⟩
 · intro m hm lt; rw [←mem]
   exact Classical.byContradiction (fun h => Nat.not_le_of_lt lt (h4 m ⟨hm,h⟩))


section
variable {a : Nat → Nat} {d : Nat → Int} (g : ∀ k, Rule a d k)
include g
theorem distinct (i j : Nat) (ne : i ≠ j) : a i ≠ a j ∧ d i ≠ d j := by
 rcases Nat.lt_or_gt_of_ne ne with h|h
 · cases j with
   | zero => omega
   | succ k => exact (g k).2.2.2.1 i (by omega)
 · cases i with
   | zero => omega
   | succ k =>
     obtain ⟨u,v⟩ := (g k).2.2.2.1 j (by omega)
     exact ⟨Ne.symm u,Ne.symm v⟩

def losses (d : Nat → Int) (n : Nat) :=
 (((List.range n).map fun i => d (i+1)).filter fun x => x < 0).map fun x => (-x).toNat

theorem lossND (n : Nat) : (losses d n).Nodup ∧ ∀ x ∈ losses d n, 0 < x := by
 have h : ((List.range n).map fun i => d (i+1)).Nodup :=
  List.Pairwise.map _ (fun i j ne => (distinct g (i+1) (j+1) (by omega)).2) List.nodup_range
 generalize he : (List.range n).map (fun i => d (i+1)) = l at h
 unfold losses; rw [he]; clear he
 induction l with
 | nil => simp
 | cons x l ih =>
  rw [List.nodup_cons] at h
  specialize ih h.2
  rw [List.filter_cons]; split
  · rename_i test; simp at test
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,forall_eq_or_imp]
    refine ⟨⟨?_,ih.1⟩,by omega,ih.2⟩
    intro mem
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp mem
    simp at hz
    exact h.1 (by rw [show x=z by omega]; exact hz.1)
  · exact ih

omit g in
theorem triangular (l : List Nat) (nd : l.Nodup) (pos : ∀ x ∈ l, 0 < x) :
 l.length*(l.length+1) ≤ 2*l.sum := by
 suffices ∀ n, ∀ r : List Nat, r.length=n → r.Nodup → (∀ x ∈ r, 0 < x) →
    n*(n+1) ≤ 2*r.sum from this _ l rfl nd pos
 intro n
 induction n with
 | zero => simp
 | succ n ih =>
  intro r len hr hp
  have large : ∃ x ∈ r, n+1 ≤ x := by
   apply Classical.byContradiction; intro h
   have sub : 0::r ⊆ List.range (n+1) := by
    intro x hx; simp at hx ⊢; grind
   have nd' := List.nodup_cons.mpr (And.intro (show 0 ∉ r from by grind) hr)
   have := nd'.length_le_of_subset sub; simp [len] at this; omega
  obtain ⟨x,hx,b⟩ := large
  have recu := ih (r.erase x) (by rw [List.length_erase_of_mem hx,len]; rfl)
    (hr.erase _) (fun y hy => hp y (List.mem_of_mem_erase hy))
  have add (t : List Nat) (mem : x ∈ t) : t.sum=(t.erase x).sum+x := by
   induction t with
   | nil => simp at mem
   | cons y t it =>
    by_cases eq : y=x
    · subst y; simp [Nat.add_comm]
    · simp [List.erase_cons,eq,it (by grind),Nat.add_assoc]
  have := add r hx; grind

theorem telescope (N n : Nat) (le : n ≤ N) :
 a n + (losses d n).sum ≤ a 0 + (2*N+1)*(n-(losses d n).length) := by
 induction n with
 | zero => simp [losses]
 | succ n ih =>
  specialize ih (by omega)
  obtain ⟨_,u,v,_⟩ := g n
  have len : (losses d n).length ≤ n := by
   unfold losses; rw [List.length_map]; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  by_cases h : d (n+1)<0
  · have eq : losses d (n+1)=losses d n ++ [(-(d (n+1))).toNat] := by
     simp [losses,List.range_succ,h]
    rw [eq,List.sum_append,List.length_append]; simp; omega
  · have eq : losses d (n+1)=losses d n := by simp [losses,List.range_succ,h]
    rw [eq,show n+1-(losses d n).length=n-(losses d n).length+1 by omega,Nat.mul_add]
    omega


omit g in
theorem cut (l : List Nat) (nd : l.Nodup) (f : Nat → Nat)
 (inj : ∀ i j, i ≠ j → f i ≠ f j) (m : Nat) :
 ∃ r : List Nat, r.Nodup ∧ r.length+m ≥ l.length ∧ ∀ i ∈ r, i ∈ l ∧ m ≤ f i := by
 let r := l.filter fun i => m ≤ f i
 let t := l.filter fun i => f i < m
 have len : r.length+t.length=l.length := by
  unfold r t; clear nd
  induction l with
  | nil => simp
  | cons x l ih =>
   by_cases h : m ≤ f x
   · simp [h,Nat.not_lt.mpr h]; omega
   · simp [h,Nat.lt_of_not_ge h]; omega
 have ht : (t.map f).Nodup := List.Pairwise.map f inj (List.Pairwise.filter _ nd)
 have sub : t.map f ⊆ List.range m := by
  intro y hy; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  simp [t] at hx; exact List.mem_range.mpr hx.2
 have := ht.length_le_of_subset sub; rw [List.length_map,List.length_range] at this
 exact ⟨r,List.Pairwise.filter _ nd,by omega,by simp [r]⟩

theorem many (m N : Nat) (pos : 0<m) (absent : ∀ i ≤ N, a i ≠ m) :
 N ≤ (losses d N).length+2*m+1 := by
 obtain ⟨r,hr,lr,mr⟩ := cut (List.range N) List.nodup_range a
    (fun i j ne => (distinct g i j ne).1) m
 obtain ⟨t,ht,lt,mt⟩ := cut r hr (fun i => a (i+1))
    (fun i j ne => (distinct g (i+1) (j+1) (by omega)).1) m
 have sub : (t.map a) ⊆ ((m:Int)-d 0).toNat :: (losses d N).map (fun x => m+x) := by
  intro y hy; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  obtain ⟨ir,h1⟩ := mt i hi
  obtain ⟨il,h2⟩ := mr i ir
  rw [List.mem_range] at il
  have ne := absent i (by omega)
  have ne' := absent (i+1) (by omega)
  rcases (g i).2.2.2.2 m pos (by omega) with ⟨j,hj,eq⟩|⟨j,hj,eq⟩
  · exact False.elim (absent j (by omega) eq)
  cases j with
  | zero => exact List.mem_cons.mpr (.inl (by omega))
  | succ j =>
   apply List.mem_cons.mpr; right
   apply List.mem_map.mpr
   refine ⟨(-d (j+1)).toNat,List.mem_map.mpr ⟨d (j+1),?_,rfl⟩,by omega⟩
   exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩,
     decide_eq_true (by omega)⟩
 have nd : (t.map a).Nodup := List.Pairwise.map a (fun i j ne => (distinct g i j ne).1) ht
 have := nd.length_le_of_subset sub
 simp only [List.length_map,List.length_cons,List.length_range] at this lr; omega


theorem bound (m : Nat) (pos : 0<m) :
 ∃ i, i+1 ≤ 16*m+4+4*Nat.sqrt (a 0) ∧ a i=m := by
 let r := Nat.sqrt (a 0)
 let N := 16*m+3+4*r
 apply Classical.byContradiction; intro h
 have no : ∀ i ≤ N, a i ≠ m := by
  intro i hi eq; exact h ⟨i,by unfold N r at hi; omega,eq⟩
 have q := many g m N pos no
 obtain ⟨nd,po⟩ := lossND g N
 have tri := triangular _ nd po
 have tel := telescope g N N (Nat.le_refl _)
 have ub := Nat.mul_le_mul_left (2*N+1) (show N-(losses d N).length ≤ 2*m+1 by omega)
 have lo : 14*m+2+4*r ≤ (losses d N).length := by unfold N at *; omega
 have sq := Nat.mul_le_mul lo (show 14*m+2+4*r ≤ (losses d N).length+1 by omega)
 have sr : a 0 < (r+1)*(r+1) := Nat.lt_succ_sqrt _
 have bad : (14*m+2+4*r)*(14*m+2+4*r) ≤
    2*((r+1)*(r+1)+(2*N+1)*(2*m+1)) := by omega
 unfold N at bad
 cases m with
 | zero => omega
 | succ m =>
   have eq : (14*(m+1)+2+4*r)*(14*(m+1)+2+4*r) =
    2*((r+1)*(r+1)+(2*(16*(m+1)+3+4*r)+1)*(2*(m+1)+1)) +
     20+100*m+76*r+68*m*m+80*m*r+14*r*r := by grind
   omega
end

theorem Part1 :
 A s e 0=s ∧ D s e 0=e ∧ (∀ k, Rule (A s e) (D s e) k) ∧
 (∀ i j, A s e i=A s e j → i=j) ∧ (∀ i j, D s e i=D s e j → i=j) ∧
 (∀ k, D s e (k+1) ≠ 0) ∧ (∀ i, A s e i=0 ↔ i=0 ∧ s=0) ∧
 (∀ m, 0<m → ∃ i, i+1 ≤ 16*m+4+4*Nat.sqrt s ∧ A s e i=m) := by
 have base : A s e 0=s := by unfold A; rw [seq]
 have g := greedy s e
 refine ⟨base,by unfold D; rw [seq],g,?_,?_,?_,?_,?_⟩
 · exact fun i j eq => Classical.byContradiction (fun h => (distinct g i j h).1 eq)
 · exact fun i j eq => Classical.byContradiction (fun h => (distinct g i j h).2 eq)
 · intro k
   have := (g k).2.2.1
   have := (distinct g k (k+1) (by omega)).1
   omega
 · intro i; cases i with
   | zero => simp [base]
   | succ k => have := (g k).1; omega
 · intro m pos; simpa [base] using bound g m pos







theorem mapOn {l : List Nat} (nd : l.Nodup) (f : Nat → Nat)
 (inj : ∀ i ∈ l, ∀ j ∈ l, f i=f j → i=j) : (l.map f).Nodup := by
 induction l with
 | nil => simp
 | cons x l ih =>
  rw [List.nodup_cons] at nd
  rw [List.map_cons,List.nodup_cons]
  constructor
  · intro h; obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
    exact nd.1 ((inj y (by simp [hy]) x (by simp) eq) ▸ hy)
  · exact ih nd.2 (fun i hi j hj => inj i (by simp [hi]) j (by simp [hj]))

-- L contains origins of positive steps, M records arrivals clearing the first hole.
theorem positiveCriterion (a : Nat → Nat) (d : Nat → Int) (g : ∀ k, Rule a d k)
 (N H c : Nat) (pc : 0<c) (L M : List Nat) (nl : L.Nodup) (nm : M.Nodup)
 (left : ∀ i ∈ L, i<N ∧ 0<a i ∧ a i≤H ∧ a i<a (i+1))
 (right : ∀ j ∈ M, j≤N ∧ 0<a j ∧ a j≤H ∧
     ∀ x : Nat, 0<x → x<a j → ∃ k<j, a k=x)
 (excess : H+2*c ≤ L.length+M.length) : ∃ i ≤ N, d i=(c:Int) := by
 apply Classical.byContradiction; intro missing
 let f (i : Nat) := if a (i+1) ≤ a i+c then H+c+(a (i+1)-a i) else a i+c
 have spec (i : Nat) (hi : i ∈ L) :
    (a (i+1) < a i+c ∧ f i=H+c+(a (i+1)-a i)) ∨
    (a i+c<a (i+1) ∧ f i=a i+c) := by
  have h := left i hi
  have ne : a (i+1) ≠ a i+c := fun eq =>
    missing ⟨i+1,by omega,by have := (g i).2.2.1; omega⟩
  unfold f; split <;> omega
 have fl := mapOn nl f (by
  intro i hi j hj eq
  have := left i hi
  have := left j hj
  have := spec i hi
  have := spec j hj
  have := (g i).2.2.1
  have := (g j).2.2.1
  apply Classical.byContradiction; intro ne
  have := (distinct g i j ne).1
  have := (distinct g (i+1) (j+1) (by omega)).2
  omega)
 have am := mapOn nm a (fun i _ j _ eq =>
    Classical.byContradiction (fun ne => (distinct g i j ne).1 eq))
 have nd : (L.map f ++ M.map a).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨fl,am,?_⟩
  intro x hx y hy eq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
  obtain ⟨ni,pi,bi,ri⟩ := left i hi
  obtain ⟨nj,pj,bj,mj⟩ := right j hj
  obtain ⟨lt,fx⟩ := (spec i hi).resolve_left (by omega)
  obtain ⟨k,hk,ak⟩ := mj (a i) pi (by omega)
  have ki : k=i := Classical.byContradiction (fun ne => (distinct g k i ne).1 ak)
  rcases (g i).2.2.2.2 (a j) pj (by omega) with ⟨u,hu,au⟩|⟨u,hu,du⟩
  · exact (distinct g u j (by omega)).1 au
  · exact missing ⟨u,by omega,by omega⟩
 have sub : 0::(L.map f ++ M.map a) ⊆ List.range (H+2*c) := by
  intro z hz; rw [List.mem_range]
  rcases List.mem_cons.mp hz with rfl|h
  · omega
  rcases List.mem_append.mp h with hl|hm
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    have := left i hi; have := spec i hi; omega
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    have := right j hj; omega
 have nz : 0 ∉ L.map f ++ M.map a := by
  intro h
  rcases List.mem_append.mp h with hl|hm
  · obtain ⟨i,hi,eq⟩ := List.mem_map.mp hl
    have := left i hi; have := spec i hi; omega
  · obtain ⟨j,hj,eq⟩ := List.mem_map.mp hm
    have := right j hj; omega
 have := (List.nodup_cons.mpr ⟨nz,nd⟩).length_le_of_subset sub
 simp at this; omega
end Kimberling
#print axioms Kimberling.positiveCriterion
#print axioms Kimberling.Part1

