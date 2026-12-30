import Std

/-!
# Mixed blocks of a set partition (A124418)

Restricted-growth histories in the order 2,4,...,1,3,... .
The first pass has only ordinary births and joins. At the start of the
second pass all old blocks are inactive. A first odd entry in an inactive
block activates it. Active labels are in order of their first odd entry,
so every action names a unique block or creates a new one. Deleting the
last entry recovers its action uniquely. This works for arbitrary sizes
of the two disjoint sets.
-/
namespace MixedPartitions

inductive Move where
  | fresh
  | join (label : Nat)
  | activate (label : Nat)
  deriving DecidableEq
open Move
abbrev Word := List Move

/-- e lists the untouched blocks of the first color. The j currently
active blocks have indices 0,...,j-1 in birth order for this color. -/
def options (e : List Nat) (j : Nat) : List Move :=
  fresh :: ((List.range j).map join ++ e.map activate)

def rest (e : List Nat) : Move → List Nat
  | activate x => e.erase x
  | _ => e

def advance (j : Nat) : Move → Nat
  | join _ => j
  | _ => j+1

def histories (e : List Nat) (j : Nat) : Nat → List Word
  | 0 => [[]]
  | m+1 => (options e j).flatMap fun a =>
      (histories (rest e a) (advance j a) m).map (a :: ·)

/-- The ordinary restricted-growth rule, with no inactive blocks.
The i-th fresh occurrence creates block i-1. -/
def parts (m : Nat) := histories [] 0 m

def blocks : Word → Nat
  | [] => 0
  | join _ :: w => blocks w
  | _ :: w => blocks w + 1

/-- Each activation is the first odd entry in one even block. -/
def selected : Word → List Nat
  | [] => []
  | activate x :: w => x :: selected w
  | _ :: w => selected w

def Legal (e : List Nat) (j : Nat) : Word → Prop
  | [] => True
  | fresh :: w => Legal e (j+1) w
  | join x :: w => x < j ∧ Legal e j w
  | activate x :: w => x ∈ e ∧ Legal (e.erase x) (j+1) w

theorem histories_spec (e : List Nat) (j m : Nat) (w : Word) :
    w ∈ histories e j m ↔ w.length=m ∧ Legal e j w := by
  induction m generalizing e j w with
  | zero => cases w <;> simp [histories, Legal]
  | succ m ih =>
    cases w with
    | nil => simp [histories]
    | cons a w =>
      have eq : a :: w ∈ histories e j (m+1) ↔
          a ∈ options e j ∧ w ∈ histories (rest e a) (advance j a) m := by
        simp only [histories,List.mem_flatMap,List.mem_map,List.cons.injEq]
        constructor
        · rintro ⟨b,hb,l,hl,rfl,rfl⟩; exact ⟨hb,hl⟩
        · exact fun ⟨u,v⟩ => ⟨a,u,w,v,rfl,rfl⟩
      rw [eq,ih]
      cases a <;> simp [Legal,options,rest,advance] <;> grind

private theorem map_nd {α β : Type} {l : List α} (d : l.Nodup) (f : α → β)
    (inj : ∀ a b, f a = f b → a=b) : (l.map f).Nodup :=
  List.Pairwise.map f (fun a b h he => h (inj a b he)) d

private theorem opts_nd {e : List Nat} (he : e.Nodup) (j : Nat) :
    (options e j).Nodup := by
  rw [options,List.nodup_cons,List.nodup_append]
  refine ⟨by simp, map_nd List.nodup_range join (by simp), map_nd he activate (by simp),?_⟩
  simp

theorem histories_nodup {e : List Nat} (he : e.Nodup) (j m : Nat) :
    (histories e j m).Nodup := by
  induction m generalizing e j with
  | zero => simp [histories]
  | succ m ih =>
    rw [histories,List.Nodup,List.pairwise_flatMap]
    constructor
    · intro a _
      have d : (rest e a).Nodup := by
        cases a <;> simp only [rest] <;> first | exact he | exact he.erase _
      exact map_nd (ih d _) (a :: ·) (by simp)
    · apply List.Pairwise.imp _ (opts_nd he j)
      intro a b ne x hx y hy hxy
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact ne (List.cons.inj hxy).1

/-- Count the second pass by *filtering* the unrestricted histories. -/
def extensions (e : List Nat) (j m k : Nat) :=
  ((histories e j m).filter (fun w => (selected w).length == k)).length

def mixed (u v k : Nat) : Nat :=
  ((parts u).map fun p => extensions (List.range (blocks p)) 0 v k).sum

def T (n k : Nat) := mixed (n/2) ((n+1)/2) k


/-! ## Explicit splitting and gluing of the two colors -/

/-- Restriction to the second color. The first occurrence in a mixed block
becomes a new block of this restricted partition. -/
def restrictOdd : Word → Word
  | [] => []
  | join x :: w => join x :: restrictOdd w
  | _ :: w => fresh :: restrictOdd w

def marks : Word → List Bool
  | [] => []
  | join _ :: w => marks w
  | fresh :: w => false :: marks w
  | activate _ :: w => true :: marks w

def ones : List Bool → Nat
  | [] => 0
  | true :: l => ones l + 1
  | false :: l => ones l

/-- Pair each marked odd birth with the next label in the ordered
selection of even blocks. The fallback case is unreachable on legal data. -/
def glue : Word → List Bool → List Nat → Word
  | [], _, _ => []
  | join x :: w, b, s => join x :: glue w b s
  | fresh :: w, false :: b, s => fresh :: glue w b s
  | fresh :: w, true :: b, x :: s => activate x :: glue w b s
  | _, _, _ => []

def Draw : List Nat → List Nat → Prop
  | _, [] => True
  | e, x :: s => x ∈ e ∧ Draw (e.erase x) s

private theorem draw_spec {e : List Nat} (he : e.Nodup) (s : List Nat) :
    Draw e s ↔ s.Nodup ∧ ∀ x ∈ s, x ∈ e := by
  induction s generalizing e with
  | nil => simp [Draw]
  | cons x s ih =>
    rw [Draw,ih (he.erase x),List.nodup_cons]
    simp only [List.mem_cons,he.mem_erase_iff]
    grind

private theorem split_spec {w : Word} {e : List Nat} {j : Nat} (l : Legal e j w) :
    (restrictOdd w).length=w.length ∧ Legal [] j (restrictOdd w) ∧
    (marks w).length=blocks (restrictOdd w) ∧ ones (marks w)=(selected w).length ∧
    Draw e (selected w) ∧ glue (restrictOdd w) (marks w) (selected w)=w := by
  induction w generalizing e j with
  | nil => simp [restrictOdd,Legal,marks,selected,blocks,ones,Draw,glue]
  | cons a w ih =>
    cases a with
    | fresh =>
      obtain ⟨l1,l2,l3,l4,l5,l6⟩ := ih (e:=e) (j:=j+1) l
      simp [restrictOdd,Legal,marks,selected,blocks,ones,glue,l1,l2,l3,l4,l5,l6]
    | join x =>
      rw [Legal] at l
      obtain ⟨l1,l2,l3,l4,l5,l6⟩ := ih l.2
      simp [restrictOdd,Legal,marks,selected,blocks,glue,l.1,l1,l2,l3,l4,l5,l6]
    | activate x =>
      rw [Legal] at l
      obtain ⟨l1,l2,l3,l4,l5,l6⟩ := ih l.2
      simp [restrictOdd,Legal,marks,selected,blocks,ones,Draw,glue,l.1,l1,l2,l3,l4,l5,l6]

private theorem glue_spec {w : Word} {e s : List Nat} {j : Nat} {b : List Bool}
    (l : Legal [] j w) (m : b.length=blocks w) (o : ones b=s.length) (d : Draw e s) :
    let u := glue w b s
    u.length=w.length ∧ Legal e j u ∧
    restrictOdd u=w ∧ marks u=b ∧ selected u=s := by
  induction w generalizing e s j b with
  | nil =>
    have a : b=[] := List.eq_nil_of_length_eq_zero m
    subst b
    have c : s=[] := List.eq_nil_of_length_eq_zero o.symm
    subst s
    simp [glue,Legal,restrictOdd,marks,selected]
  | cons a w ih =>
    cases a with
    | activate => simp [Legal] at l
    | join x =>
      rw [Legal] at l
      obtain ⟨i1,i2,i3,i4,i5⟩ := ih l.2 m o d
      simp [glue,Legal,restrictOdd,marks,selected,l.1,i1,i2,i3,i4,i5]
    | fresh =>
      rw [Legal] at l
      cases b with
      | nil => simp [blocks] at m
      | cons c b =>
        simp only [List.length_cons,blocks,Nat.add_right_cancel_iff] at m
        cases c with
        | false =>
          obtain ⟨i1,i2,i3,i4,i5⟩ := ih l m o d
          simp [glue,Legal,restrictOdd,marks,selected,i1,i2,i3,i4,i5]
        | true =>
          cases s with
          | nil => simp [ones] at o
          | cons x s =>
            simp only [ones,List.length_cons,Nat.add_right_cancel_iff] at o
            rw [Draw] at d
            obtain ⟨i1,i2,i3,i4,i5⟩ := ih l m o d.2
            simp [glue,Legal,restrictOdd,marks,selected,d.1,i1,i2,i3,i4,i5]

/-- An unrestricted two-pass set partition with exactly k mixed blocks. -/
def Valid (u v k : Nat) (p w : Word) : Prop :=
  p ∈ parts u ∧ w ∈ histories (List.range (blocks p)) 0 v ∧ (selected w).length=k

/-- Two restricted partitions, the k marked even labels in canonical
order, k marked odd blocks, and a permutation of the marked even labels.
Reading this permutation in marked-odd birth order specifies the matching. -/
structure Triple where
  evenPart : Word
  oddPart : Word
  evenMarks : List Nat
  oddMarks : List Bool
  matching : List Nat

def Good (u v k : Nat) (t : Triple) : Prop :=
  t.evenPart ∈ parts u ∧ t.oddPart ∈ parts v ∧
  t.oddMarks.length=blocks t.oddPart ∧ ones t.oddMarks=k ∧
  t.evenMarks = (List.range (blocks t.evenPart)).filter (· ∈ t.evenMarks) ∧
  t.evenMarks.length=k ∧ t.matching.Perm t.evenMarks

def splitColors (p w : Word) : Triple :=
  ⟨p, restrictOdd w, (List.range (blocks p)).filter (· ∈ selected w), marks w, selected w⟩

def mergeColors (t : Triple) : Word × Word :=
  (t.evenPart,glue t.oddPart t.oddMarks t.matching)

theorem split_merge {u v k : Nat} {p w : Word} (h : Valid u v k p w) :
    Good u v k (splitColors p w) ∧ mergeColors (splitColors p w)=(p,w) := by
  obtain ⟨hp,hw,hk⟩ := h
  obtain ⟨len,legal⟩ := (histories_spec ..).mp hw
  obtain ⟨a,b,c,d,f,g⟩ := split_spec legal
  obtain ⟨nd,sub⟩ := (draw_spec List.nodup_range _).mp f
  let e := List.range (blocks p)
  let t := e.filter (· ∈ selected w)
  have nt : t.Nodup := List.Pairwise.filter _ List.nodup_range
  have eq : (selected w).Perm t := by
    apply (List.perm_ext_iff_of_nodup nd nt).mpr
    intro x
    simp only [t,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun hx => ⟨sub x hx,hx⟩, fun hx => hx.2⟩
  refine ⟨⟨hp,(histories_spec ..).mpr ⟨a.trans len,b⟩,c,d.trans hk,?_,
    eq.length_eq.symm.trans hk,eq⟩,?_⟩
  · change t = e.filter (· ∈ t)
    have mem (x : Nat) : (x ∈ selected w) = (x ∈ t) := propext eq.mem_iff
    exact congrArg (fun q => e.filter q) (funext fun x => by simp [mem])
  · simp [mergeColors,splitColors,g]

theorem merge_split {u v k : Nat} {t : Triple} (h : Good u v k t) :
    Valid u v k (mergeColors t).1 (mergeColors t).2 ∧
    splitColors (mergeColors t).1 (mergeColors t).2=t := by
  obtain ⟨hp,hw,m,o,eq,hk,pr⟩ := h
  obtain ⟨len,legal⟩ := (histories_spec ..).mp hw
  let e := List.range (blocks t.evenPart)
  have nd : t.evenMarks.Nodup := by rw [eq]; exact List.Pairwise.filter _ List.nodup_range
  have d : Draw e t.matching := by
    apply (draw_spec List.nodup_range _).mpr
    refine ⟨pr.symm.nodup nd,?_⟩
    intro x hx
    have l := pr.mem_iff.mp hx
    rw [eq] at l
    exact (List.mem_filter.mp l).1
  have size := pr.length_eq.trans hk
  obtain ⟨a,b,c,f,g⟩ := glue_spec legal m (o.trans size.symm) d
  refine ⟨⟨hp,(histories_spec ..).mpr ⟨a.trans len,b⟩,g ▸ size⟩,?_⟩
  have mem (x : Nat) : (x ∈ t.matching) = (x ∈ t.evenMarks) := propext pr.mem_iff
  have q : e.filter (· ∈ t.matching) = t.evenMarks :=
    (congrArg (fun z => e.filter z) (funext fun x => by simp [mem])).trans eq.symm
  simp only [splitColors,mergeColors,c,f,g]
  rw [show (List.range (blocks t.evenPart)).filter (· ∈ t.matching) = t.evenMarks from q]


/-! ## Finite sums and the marked-block triangle -/

def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose n k + choose n (k+1)

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

/-- Actual block markings in creation order. -/
def flags : Nat → Nat → List (List Bool)
  | 0, 0 => [[]]
  | 0, _+1 => []
  | n+1, 0 => (flags n 0).map (false :: ·)
  | n+1, k+1 => (flags n k).map (true :: ·) ++ (flags n (k+1)).map (false :: ·)

theorem flags_spec (n k : Nat) (b : List Bool) :
    b ∈ flags n k ↔ b.length=n ∧ ones b=k := by
  induction n generalizing b k with
  | zero => cases b <;> cases k <;> simp [flags,ones]
  | succ n ih =>
    cases b with
    | nil => cases k <;> simp [flags]
    | cons a b => cases a <;> cases k <;> simp [flags,ones,ih]

theorem flags_count (n k : Nat) :
    (flags n k).Nodup ∧ (flags n k).length=choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [flags,choose]
  | succ n ih =>
    cases k with
    | zero =>
      rw [flags,List.length_map,(ih 0).2]
      exact ⟨map_nd (ih 0).1 _ (by simp),by cases n <;> rfl⟩
    | succ k =>
      rw [flags,List.nodup_append,List.length_append,List.length_map,List.length_map,
        (ih k).2,(ih (k+1)).2]
      exact ⟨⟨map_nd (ih k).1 _ (by simp),map_nd (ih _).1 _ (by simp), by simp⟩,rfl⟩

private theorem choose_zero (n : Nat) : choose n 0=1 := by cases n <;> rfl

private theorem point_choose (n k : Nat) :
    (k+1)*choose n (k+1) = n*choose (n-1) k := by
  induction n generalizing k with
  | zero => simp [choose]
  | succ n ih =>
    rw [choose, Nat.add_sub_cancel]
    have a := ih k
    cases k with
    | zero =>
      simp only [choose_zero,Nat.mul_one,Nat.zero_add,Nat.one_mul] at a ⊢
      omega
    | succ k =>
      have b := ih k
      have eq : n * choose n (k+1) = n * (choose (n-1) k + choose (n-1) (k+1)) := by
        cases n with
        | zero => simp
        | succ n => rfl
      grind

private theorem maple {α β : Type} {l : List α} {f : α → List β} {g : β → Nat} :
    ((l.flatMap f).map g).sum = (l.map (fun x => ((f x).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

private theorem uniform {α : Type} (l : List α) (f : α → Nat) (c : Nat)
    (eq : ∀ x ∈ l, f x = c) : (l.map f).sum = l.length*c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,eq x (by simp),ih (fun y hy => eq _ (by simp [hy])),
      List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem map_scale {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    (l.map (fun x => c*f x)).sum = c*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih,Nat.mul_add]

private theorem filter_eq {α : Type} (l : List α) (f : α → Nat) (k : Nat) :
    (l.filter (fun x => f x == k)).length = (l.map (fun x => if f x = k then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : f x=k <;> simp [h,ih,Nat.add_comm]

private def weigh (e : List Nat) (j n : Nat) (g : Nat → Nat → Nat) : Nat :=
  ((histories e j n).map fun w => g (blocks w) (selected w).length).sum

private theorem weigh_step (e : List Nat) (j n : Nat) (g : Nat → Nat → Nat) :
    weigh e j (n+1) g = weigh e (j+1) n (fun i k => g (i+1) k) +
      (j * weigh e j n g +
        (e.map fun x => weigh (e.erase x) (j+1) n (fun i k => g (i+1) (k+1))).sum) := by
  unfold weigh
  rw [histories,maple,options]
  simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append,List.map_map,
    Function.comp_def,advance,rest,blocks,selected,List.length_cons]
  rw [uniform (List.range j) _ (((histories e j n).map fun w =>
        g (blocks w) (selected w).length).sum) (by intros; rfl),List.length_range]

private def ordinary (j n : Nat) (g : Nat → Nat) :=
  weigh [] j n (fun i _ => g i)

private theorem ordinary_step (j n : Nat) (g : Nat → Nat) :
    ordinary j (n+1) g = ordinary (j+1) n (fun i => g (i+1)) + j*ordinary j n g := by
  simp only [ordinary,weigh_step,List.map_nil,List.sum_nil,Nat.add_zero]

private theorem ordinary_add (j n : Nat) (f g : Nat → Nat) :
    ordinary j n (fun i => f i + g i) = ordinary j n f + ordinary j n g :=
  map_add _ (fun w => f (blocks w)) (fun w => g (blocks w))

private theorem ordinary_succ (j n : Nat) (f : Nat → Nat) :
    ordinary j (n+1) f = ordinary j n (fun i => (j+i)*f i + f (i+1)) := by
  induction n generalizing j f with
  | zero =>
    rw [ordinary_step]
    simp [ordinary,weigh,histories,blocks,Nat.add_comm]
  | succ n ih =>
    conv => lhs; rw [ordinary_step,ih,ih]
    conv => rhs; rw [ordinary_step]
    rw [show (fun i => (j+1+i)*f (i+1) + f (i+1+1)) =
      (fun i => (j+(i+1))*f (i+1) + f (i+1+1)) by funext i;rw [show j+1+i=j+(i+1) by omega]]


/-- Stirling numbers, defined independently by their standard recurrence. -/
def S2 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | n+1, i+1 => S2 n i + (i+1)*S2 n (i+1)

private theorem above {n i : Nat} (h : n < i) : S2 n i = 0 := by
  induction n generalizing i with
  | zero => cases i with
    | zero => omega
    | succ => rfl
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i => rw [S2,ih (i:=i) (by omega),ih (i:=i+1) (by omega),Nat.mul_zero]

def sum (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | i+1 => sum i f + f i

private theorem ordinary_sum (n : Nat) (g : Nat → Nat) :
    ordinary 0 n g = sum (n+1) (fun i => S2 n i*g i) := by
  induction n generalizing g with
  | zero => simp [ordinary,weigh,histories,blocks,sum,S2]
  | succ n ih =>
    rw [ordinary_succ,ih]
    have aux (m : Nat) :
        sum (m+1) (fun i => S2 (n+1) i*g i) =
          sum m (fun i => S2 n i*((0+i)*g i + g (i+1))) + m*S2 n m*g m := by
      induction m with
      | zero => simp [sum,S2]
      | succ m hm =>
        rw [sum,hm,sum,S2.eq_4 n m]
        grind
    rw [aux,above (n:=n) (i:=n+1) (by omega), Nat.mul_zero,Nat.zero_mul]
    simp only [Nat.add_zero]

theorem stirling_counts (n i : Nat) :
    ((parts n).filter (fun w => blocks w == i)).length = S2 n i := by
  rw [filter_eq _ blocks]
  change ordinary 0 n (fun j => if j=i then 1 else 0) = _
  rw [ordinary_sum]
  have pick (m : Nat) :
      sum m (fun j => S2 n j*(if j=i then 1 else 0)) = if i < m then S2 n i else 0 := by
    induction m with
    | zero => simp [sum]
    | succ m ih =>
      rw [sum,ih]
      by_cases h : m=i
      · subst m; simp
      · rw [ite_eq_right h,Nat.mul_zero,Nat.add_zero]
        split <;> split <;> first | rfl | omega
  rw [pick]; split
  · rfl
  · exact (above (by omega)).symm

/-- Count actual marked partitions, not a Stirling transform by definition. -/
def A049020 (n k : Nat) :=
  ((parts n).map fun w => (flags (blocks w) k).length).sum

private theorem marked (n k : Nat) : A049020 n k = ordinary 0 n (fun i => choose i k) := by
  unfold A049020 parts ordinary weigh
  simp only [(flags_count _ _).2]

theorem marked_stirling (n k : Nat) :
    A049020 n k = sum (n+1) (fun i => S2 n i * choose i k) :=
  (marked n k).trans (ordinary_sum n _)

/-! ## Counting gluing choices -/

private theorem extensions_eq (e : List Nat) (j n k : Nat) :
    extensions e j n k = weigh e j n (fun _ a => if a=k then 1 else 0) :=
  filter_eq (histories e j n) (fun w => (selected w).length) k

private theorem ext_zero (e : List Nat) (j n : Nat) :
    extensions e j (n+1) 0 = extensions e (j+1) n 0 + j*extensions e j n 0 := by
  simp only [extensions_eq,weigh_step,Nat.succ_ne_zero,ite_false]
  have z (x : Nat) : weigh (e.erase x) (j+1) n (fun _ _ => 0) = 0 := by
    unfold weigh
    rw [uniform _ _ 0 (by intros; rfl),Nat.mul_zero]
  rw [uniform e _ 0 (fun x _ => z x),Nat.mul_zero]
  simp only [Nat.add_zero]

private theorem ext_succ (e : List Nat) (j n k : Nat) :
    extensions e j (n+1) (k+1) = extensions e (j+1) n (k+1) +
      (j*extensions e j n (k+1) + (e.map fun x => extensions (e.erase x) (j+1) n k).sum) := by
  simp only [extensions_eq,weigh_step,Nat.add_right_cancel_iff]


private theorem choose_step (j n k : Nat) :
    ordinary j (n+1) (fun i => choose i (k+1)) =
      ordinary (j+1) n (fun i => choose i k) +
      ordinary (j+1) n (fun i => choose i (k+1)) +
      j*ordinary j n (fun i => choose i (k+1)) := by
  rw [ordinary_step]
  simp only [choose.eq_4]
  rw [ordinary_add]

/-- With e untouched blocks, mark k births of the new color and assign
them distinct labels from e. At each activation we lose exactly one choice. -/
theorem extensions_count (e : List Nat) (j n k : Nat) :
    extensions e j n k = (fact k * choose e.length k) *
      ordinary j n (fun i => choose i k) := by
  induction n generalizing e j k with
  | zero =>
    cases k <;> simp [extensions,ordinary,weigh,histories,selected,blocks,choose_zero,fact,choose]
  | succ n ih =>
    cases k with
    | zero =>
      rw [ext_zero,ih,ih,ordinary_step]
      simp only [choose_zero,fact,Nat.one_mul]
    | succ k =>
      rw [ext_succ, ih, ih, choose_step]
      have u := uniform e (fun x => extensions (e.erase x) (j+1) n k)
        ((fact k * choose (e.length-1) k) * ordinary (j+1) n (fun i => choose i k))
        (by intro x hx; rw [ih,List.length_erase_of_mem hx])
      rw [u, fact]
      have eq := point_choose e.length k
      grind

theorem mixed_count (u v k : Nat) :
    mixed u v k = fact k * A049020 u k * A049020 v k := by
  unfold mixed
  have eq (p : Word) :
      extensions (List.range (blocks p)) 0 v k =
      (fact k * A049020 v k) * (flags (blocks p) k).length := by
    rw [extensions_count,List.length_range,(flags_count _ _).2,marked]
    ac_rfl
  simp only [eq]
  rw [map_scale]
  unfold A049020
  ac_rfl

/-- Paul D. Hanna, 8 November 2006, including n=0 and k outside the row. -/
theorem hanna (n k : Nat) :
    T n k = fact k * A049020 (n/2) k * A049020 ((n+1)/2) k :=
  mixed_count _ _ _

theorem hanna_stirling (n k : Nat) :
    T n k = fact k * sum (n/2+1) (fun i => S2 (n/2) i * choose i k) *
      sum ((n+1)/2+1) (fun i => S2 ((n+1)/2) i * choose i k) := by
  rw [hanna,marked_stirling,marked_stirling]

#print axioms histories_spec
#print axioms histories_nodup
#print axioms split_merge
#print axioms merge_split
#print axioms flags_spec
#print axioms flags_count
#print axioms stirling_counts
#print axioms marked_stirling
#print axioms extensions_count
#print axioms mixed_count
#print axioms hanna
#print axioms hanna_stirling


/-! ## Independent check against the usual single alphabet of block labels

Here 0,...,m-1 are exactly the labels already present. The next entry
is at most m. Equality creates the next unused label. In particular these
are ordinary restricted-growth strings, without activation tags.
-/

def next (m x : Nat) := if x = m then m+1 else m

def rgs (m : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (List.range (m+1)).flatMap fun x => (rgs (next m x) n).map (x :: ·)

def width (m : Nat) : List Nat → Nat
  | [] => m
  | x :: xs => width (next m x) xs

/-- Count distinct block labels literally occurring on both sides. -/
def common (xs ys : List Nat) :=
  ((List.range (width 0 xs)).filter (fun x => decide (x ∈ xs ∧ x ∈ ys))).length

/-- Enumerate ordinary block-label words in the order evens followed by odds. -/
def rawCount (u v k : Nat) :=
  ((rgs 0 u).map fun xs =>
    ((rgs (width 0 xs) v).filter fun ys => common xs ys == k).length).sum

private def label (m : Nat) (a : List Nat) : Move → Nat
  | fresh => m
  | join x => a.getD x 0
  | activate x => x

private def extend (m : Nat) (a : List Nat) : Move → List Nat
  | fresh => a ++ [m]
  | join _ => a
  | activate x => a ++ [x]

/-- Translate the active labels back to their original block numbers. -/
def labels (m : Nat) (a : List Nat) : Word → List Nat
  | [] => []
  | x :: w => label m a x :: labels (next m (label m a x)) (extend m a x) w

private def State (m : Nat) (e a : List Nat) := (e ++ a).Perm (List.range m)

private theorem label_mem {a : List Nat} {x : Nat} (hx : x < a.length) :
    a.getD x 0 ∈ a := by
  rw [← List.getElem_eq_getD (h:=hx)]
  exact List.getElem_mem hx

private theorem index_labels (a : List Nat) :
    (List.range a.length).map (fun x => a.getD x 0) = a := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  rw [List.getElem_map,List.getElem_range,← List.getElem_eq_getD (h:=hi')]

private theorem option_perm {m : Nat} {e a : List Nat} (s : State m e a) :
    ((options e a.length).map (label m a)).Perm (List.range (m+1)) := by
  rw [options,List.map_cons,List.map_append,List.map_map,List.map_map,List.range_succ]
  change (m :: ((List.range a.length).map (fun x => a.getD x 0) ++ e.map id)).Perm _
  rw [index_labels,List.map_id]
  exact ((List.perm_append_comm.trans s).cons m).trans (List.perm_append_singleton _ _).symm

private theorem transition {m : Nat} {e a : List Nat} (s : State m e a)
    (x : Move) (hx : x ∈ options e a.length) :
    State (next m (label m a x)) (rest e x) (extend m a x) ∧
    (extend m a x).length = advance a.length x := by
  have old (y : Nat) (hy : y ∈ e ++ a) : y < m := List.mem_range.mp (s.mem_iff.mp hy)
  cases x with
  | fresh =>
    simp only [State,extend,label,next,rest,advance,ite_true,List.range_succ,
      List.length_append,List.length_singleton,← List.append_assoc]
    exact ⟨s.append_right _,trivial⟩
  | join j =>
    have hj : j < a.length := by simpa [options] using hx
    have l := old _ (List.mem_append_right _ (label_mem hj))
    simp only [extend,label,rest,advance,next,Nat.ne_of_lt l,ite_false,s,and_self]
  | activate i =>
    have hi : i ∈ e := by simpa [options] using hx
    have l := old _ (List.mem_append_left _ hi)
    simp only [State,extend,label,next,rest,advance,Nat.ne_of_lt l,ite_false,
      List.length_append,List.length_singleton,← List.append_assoc]
    refine ⟨?_,trivial⟩
    exact (List.perm_append_singleton _ _).trans
      (((List.perm_cons_erase hi).append_right a).symm.trans s)

private theorem flat_perm {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, (f x).Perm (g x)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact .refl _
  | cons x l ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (h x (by simp)).append (ih (fun y hy => h _ (by simp [hy])))

private theorem label_perm {m : Nat} {e a : List Nat} (s : State m e a) (n : Nat) :
    ((histories e a.length n).map (labels m a)).Perm (rgs m n) := by
  induction n generalizing m e a with
  | zero => exact .refl _
  | succ n ih =>
    rw [histories,List.map_flatMap,rgs]
    have h := (option_perm s).flatMap_right
      (fun x => (rgs (next m x) n).map (x :: ·))
    rw [List.flatMap_map] at h
    refine List.Perm.trans (flat_perm ?_) h
    intro x hx
    obtain ⟨t,l⟩ := transition s x hx
    rw [List.map_map,← l]
    have p := (ih t).map (label m a x :: ·)
    rw [List.map_map] at p
    exact p

/-- For the first pass, the labels that occur are exactly the initial
interval of block numbers. -/
private theorem first_labels {a : List Nat} {m : Nat} {w : Word}
    (s : State m [] a) (l : Legal [] a.length w) :
    width m (labels m a w) = m + blocks w ∧
    ∀ x, x ∈ a ∨ x ∈ labels m a w ↔ x < m + blocks w := by
  induction w generalizing a m with
  | nil =>
    have mem (x) : x ∈ a ↔ x < m := by simpa using s.mem_iff (a:=x)
    simp [labels,width,blocks,mem]
  | cons x w ih =>
    cases x with
    | activate => simp [Legal] at l
    | join j =>
      obtain ⟨h,b⟩ := ih s l.2
      have mem := label_mem l.1
      simp only [labels,label,extend,next,ite_false,
        Nat.ne_of_lt (List.mem_range.mp (s.mem_iff.mp (List.mem_append_right _ mem))),
        width,blocks,List.mem_cons,h]
      grind
    | fresh =>
      have t : State (m+1) [] (a++[m]) := by
        unfold State
        rw [List.range_succ]
        simpa using s.append_right [m]
      obtain ⟨h,b⟩ := ih t (by simpa [Legal] using l)
      simp only [labels,label,extend,next,ite_true,width,blocks,List.mem_cons,h]
      simp only [List.mem_append,List.mem_singleton] at b
      constructor
      · omega
      · intro y; specialize b y; grind


private theorem touched {e a : List Nat} {m : Nat} {w : Word}
    (s : State m e a) (l : Legal e a.length w) (z : Nat) (hz : z ∈ e) :
    z ∈ labels m a w ↔ z ∈ selected w := by
  induction w generalizing e a m with
  | nil => simp [labels,selected]
  | cons x w ih =>
    have nd : (e++a).Nodup := s.symm.nodup List.nodup_range
    have ok : x ∈ options e a.length ∧ Legal (rest e x) (advance a.length x) w := by
      cases x <;> simp [Legal,options,rest,advance] at l ⊢ <;> exact l
    obtain ⟨t,eq⟩ := transition s x ok.1
    have lem := ih t (eq.symm ▸ ok.2)
    rw [labels,List.mem_cons]
    cases x with
    | fresh =>
      have lt := List.mem_range.mp (s.mem_iff.mp (List.mem_append_left _ hz))
      rw [label,or_iff_right (Nat.ne_of_lt lt)]
      exact lem hz
    | join i =>
      have ne := (List.nodup_append.mp nd).2.2 z hz _ (label_mem l.1)
      rw [label,or_iff_right ne]
      exact lem hz
    | activate i =>
      rw [label,selected,List.mem_cons]
      by_cases h : z=i
      · simp [h]
      · rw [or_iff_right h,or_iff_right h]
        exact lem ((List.mem_erase_of_ne h).mpr hz)

private theorem common_eq {p w : Word} (a : Legal [] 0 p)
    (b : Legal (List.range (blocks p)) 0 w) :
    common (labels 0 [] p) (labels (blocks p) [] w) = (selected w).length := by
  obtain ⟨h,m⟩ := first_labels (m:=0) (a:=[]) (by exact .refl _) a
  simp only [List.not_mem_nil,false_or,Nat.zero_add] at h m
  have st : State (blocks p) (List.range (blocks p)) [] := by simp [State]
  have d := (split_spec b).2.2.2.2.1
  obtain ⟨nd,sub⟩ := (draw_spec List.nodup_range _).mp d
  unfold common
  rw [h]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ List.nodup_range) nd).mpr
  intro x
  simp only [List.mem_filter,decide_eq_true_eq,m]
  exact ⟨fun h => (touched st b x h.1).mp h.2.2,
    fun h => ⟨sub x h,List.mem_range.mp (sub x h),(touched st b x (sub x h)).mpr h⟩⟩

private theorem sum_perm {u v : List Nat} (h : u.Perm v) : u.sum = v.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ h g => exact h.trans g

private theorem sum_agree {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

/-- Equivalence of the two-pass count and an independent enumeration
by ordinary restricted-growth strings with exactly k shared labels. -/
theorem raw_eq (u v k : Nat) : rawCount u v k = mixed u v k := by
  unfold rawCount mixed parts
  have p := label_perm (m:=0) (a:=[]) (e:=[]) (.refl _) u
  refine (sum_perm (p.symm.map _)).trans ?_
  rw [List.map_map]
  apply sum_agree
  intro q hq
  have l := ((histories_spec ..).mp hq).2
  have e := (first_labels (m:=0) (a:=[]) (.refl _) l).1
  rw [Nat.zero_add] at e
  simp only [Function.comp_def,e]
  have r := label_perm (m:=blocks q) (a:=[]) (e:=List.range (blocks q)) (by simp [State]) v
  refine (r.symm.filter _).length_eq.trans ?_
  unfold extensions
  rw [filter_eq _ (common (labels 0 [] q)), List.map_map, filter_eq _ (fun w => (selected w).length)]
  apply sum_agree
  intro w hw
  simp only [Function.comp_def,common_eq l ((histories_spec ..).mp hw).2]

theorem hanna_rgs (n k : Nat) :
    rawCount (n/2) ((n+1)/2) k = fact k * A049020 (n/2) k * A049020 ((n+1)/2) k :=
  (raw_eq ..).trans (hanna n k)

#print axioms raw_eq
#print axioms hanna_rgs

end MixedPartitions
