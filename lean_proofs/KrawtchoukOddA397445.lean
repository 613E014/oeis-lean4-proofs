import KConvR6
import KrawtchoukSlopeR6

/-!
# Krawtchouk permanents in odd orders

In order 4m+1 each mirrored column pair acts on the even and odd rows by
a difference of two squares. This gives an exact reduction to products of
smaller permanents with duplicate columns. We compute exact valuations at
orders 5, 9 and 17, bound the valuation for every order 2^k+1, and prove
auxiliary results for the general valuation argument.
-/

namespace Krawtchouk.Odd

open Krawtchouk.More
set_option maxHeartbeats 1200000

private abbrev Bi := List Nat → List Nat → Int
private def ev (i : Nat) := 2*i
private def od (i : Nat) := 2*i+1
private def joinedRows (a b : List Nat) := a.map ev ++ b.map od
private def pull (F : FunL) : Bi := fun a b => F (joinedRows a b)
private def prodF (F G : FunL) : Bi := fun a b => F a * G b
private def diffF (F G : Bi) : Bi := fun a b => F a b - G a b

private def act (f g : Nat → Int) (F : Bi) : Bi :=
  fun a b => D f (fun t => F t b) a + D g (F a) b

private theorem dmap (f : Nat → Int) (j : Nat → Nat) (F : FunL) (a : List Nat) :
    D f F (a.map j) = D (fun i => f (j i)) (fun t => F (t.map j)) a := by
  induction a generalizing F with
  | nil => rfl
  | cons i a ih =>
    rw [List.map_cons,D,D,ih]
    rfl

private theorem pullD (f : Nat → Int) (F : FunL) :
    pull (D f F) = act (fun i => f (ev i)) (fun i => f (od i)) (pull F) := by
  funext a b
  induction a generalizing F with
  | nil =>
    change D f F (b.map od) = 0 + D (fun i => f (od i)) (fun t => F (t.map od)) b
    rw [dmap, Int.zero_add]
  | cons i a ih =>
    change f (ev i) * F (joinedRows a b) + pull (D f (pre (ev i) F)) a b =
      (f (ev i) * F (joinedRows a b) +
        D (fun i => f (ev i)) (fun t => F (ev i :: joinedRows t b)) a) +
        D (fun i => f (od i)) (fun t => F (ev i :: joinedRows a t)) b
    rw [ih, Int.add_assoc]
    rfl

private theorem dsub (f : Nat → Int) (F G : FunL) (a : List Nat) :
    D f (fun r => F r-G r) a = D f F a-D f G a := by
  simpa only [Int.neg_one_mul, Int.add_comm, Int.sub_eq_add_neg] using
    lin f G F (-1) a

private theorem dscale (f : Nat → Int) (F : FunL) (c : Int) (a : List Nat) :
    D f (fun t => c*F t) a = c*D f F a := by
  induction a generalizing F with
  | nil => simp [D]
  | cons i a ih =>
    rw [D,D,show pre i (fun t => c*F t) = (fun t => c*pre i F t) by rfl,ih]
    grind only

private theorem dneglem (f : Nat → Int) (F : FunL) :
    D (fun i => -f i) F = fun t => -D f F t := by
  funext a
  induction a generalizing F with
  | nil => rfl
  | cons i a ih => rw [D, D, ih]; grind only

private theorem dzero (F : FunL) : D (fun _ => 0) F = fun _ => 0 := by
  funext a
  induction a generalizing F with
  | nil => rfl
  | cons i a ih => rw [D,ih]; simp

private theorem act_sub (f g : Nat → Int) (F G : Bi) :
    act f g (diffF F G) = diffF (act f g F) (act f g G) := by
  funext a b
  unfold act diffF
  simp only [dsub]
  grind only

private theorem act_prod (f g : Nat → Int) (F G : FunL) (a b : List Nat) :
    act f g (prodF F G) a b = D f F a * G b + F a * D g G b := by
  unfold act prodF
  rw [show (fun t => F t * G b) = (fun t => G b * F t) by funext; grind only,
      dscale, dscale]
  grind only

private theorem act_pair (f g : Nat → Int) (F G : FunL) :
    act f g (act f (fun i => -g i) (prodF F G)) =
      diffF (prodF (D f (D f F)) G) (prodF F (D g (D g G))) := by
  have first : act f (fun i => -g i) (prodF F G) =
      diffF (prodF (D f F) G) (prodF F (D g G)) := by
    funext a b
    rw [act_prod, dneglem]
    simp only [diffF,prodF]; grind only
  rw [first,act_sub]
  funext a b
  simp only [diffF,act_prod,prodF]
  grind only

private def action (M : Mat) : List Nat → Bi → Bi
  | [], F => F
  | j::js, F => act (fun i => M (ev i) j) (fun i => M (od i) j) (action M js F)

private theorem action_append (M : Mat) (c d : List Nat) (F : Bi) :
    action M (c++d) F = action M c (action M d F) := by
  induction c with
  | nil => rfl
  | cons i c ih => rw [List.cons_append,action,action,ih]

private theorem action_sub (M : Mat) (c : List Nat) (F G : Bi) :
    action M c (diffF F G) = diffF (action M c F) (action M c G) := by
  induction c with
  | nil => rfl
  | cons i c ih => rw [action,ih,act_sub,action,action]

private theorem action_pull (M : Mat) (c : List Nat) :
    pull (J M c) = action M c (prodF (E 0) (E 0)) := by
  induction c with
  | nil =>
    funext a b
    cases a <;> cases b <;> simp [pull,J,action,prodF,E,joinedRows]
  | cons j c ih => rw [J,pullD,ih,action]; rfl

private def pairs (N : Nat) : List Nat → List Nat
  | [] => []
  | j::c => pairs N c ++ [j,N-j]

private theorem pairs_perm (N : Nat) (c : List Nat) :
    (pairs N c).Perm (c ++ c.map (fun i => N-i)) := by
  induction c with
  | nil => exact .refl _
  | cons i c ih =>
    rw [pairs, List.cons_append, List.map_cons]
    apply List.perm_middle.trans
    apply List.Perm.cons
    apply List.perm_middle.trans
    rw [List.append_nil]
    exact ((ih).cons _).trans List.perm_middle.symm

private theorem row_order (t : Nat) :
    (joinedRows (List.range (t+1)) (List.range t)).Perm (List.range (2*t+1)) := by
  induction t with
  | zero => exact .refl _
  | succ t ih =>
    have step : joinedRows (List.range (t+1+1)) (List.range (t+1)) =
        (List.range (t+1)).map ev ++
        ev (t+1) :: ((List.range t).map od ++ [od t]) := by
      unfold joinedRows
      rw [List.range_succ (n := t+1), List.map_append, List.append_assoc]
      rw [show (List.range (t+1)).map od = (List.range t).map od ++ [od t] by
        rw [List.range_succ, List.map_append]; rfl]
      rfl
    rw [step,show 2*(t+1)+1 = 2*t+1+1+1 by omega, List.range_succ (n := 2*t+1+1),
      List.range_succ (n := 2*t+1)]
    apply List.perm_middle.trans
    rw [← List.append_assoc,show ev (t+1)=2*t+1+1 by unfold ev; omega]
    apply List.Perm.trans _ List.perm_middle.symm
    rw [List.append_nil]
    exact List.Perm.cons _ (ih.append_right [od t])

private theorem col_order (t : Nat) :
    (pairs (2*t) (List.range t) ++ [t]).Perm (List.range (2*t+1)) := by
  have hh : ((List.range t).map (fun i => 2*t-i)).Perm
      ((List.range t).map (fun i => t+1+i)) := by
    cases t with
    | zero => exact .refl _
    | succ t =>
      have eq := (List.reverse_perm (List.range (t+1))).map (fun i => t+1+1+i)
      rw [← range_map_sub_eq_reverse, List.map_map] at eq
      refine (List.Perm.of_eq ?_).trans eq
      apply List.map_congr_left
      intro i hi
      simp only [Function.comp_apply]
      rw [List.mem_range] at hi
      omega
  have rr : List.range (2*t+1) =
      List.range t ++ (t :: (List.range t).map (fun i => t+1+i)) := by
    rw [show 2*t+1 = t+1+t by omega, List.range_add, List.range_succ, List.append_assoc]
    rfl
  rw [rr]
  apply List.perm_middle.trans
  apply List.Perm.trans _ List.perm_middle.symm
  rw [List.append_nil]
  exact List.Perm.cons _ ((pairs_perm _ _).trans (hh.append_left _))

private theorem jperm (M : Mat) {c d : List Nat} (h : c.Perm d) : J M c = J M d := by
  induction h with
  | nil => rfl
  | cons i _ ih => rw [J,J,ih]
  | swap x y l => simp only [J]; funext; exact commute _ _ _ _
  | trans _ _ ih hi => exact ih.trans hi

private theorem mirror_even (N j : Nat) (h : j ≤ N) :
    (fun i => K N (ev i) (N-j)) = fun i => K N (ev i) j := by
  funext i
  rw [mirrorCol _ _ _ h,ev,Int.pow_mul, show (-1:Int)^2=1 by decide,Int.one_pow,Int.one_mul]

private theorem mirror_odd (N j : Nat) (h : j ≤ N) :
    (fun i => K N (od i) (N-j)) = fun i => -K N (od i) j := by
  funext i
  rw [mirrorCol _ _ _ h,neg_one_pow_odd (od i) (by unfold od;omega),Int.neg_one_mul]

def evenRows (N : Nat) : Mat := fun i j => K N (ev i) j
def oddRows (N : Nat) : Mat := fun i j => K N (od i) j

/-- Assign the pair to the first group twice or to the second group twice.
A mixed assignment cancels with its reflection. -/
def distribute (f : List Nat → List Nat → Int) : List Nat → List Nat → List Nat → Int
  | [], u, v => f u v
  | j::c, u, v => distribute f c (j::j::u) v - distribute f c u (j::j::v)

private theorem pairs_eval (N : Nat) (a b c : List Nat) (hc : ∀ j ∈ c, j ≤ N)
    (u v : List Nat) :
    action (K N) (pairs N c) (prodF (J (evenRows N) u) (J (oddRows N) v)) a b =
      distribute (fun r s => J (evenRows N) r a * J (oddRows N) s b) c u v := by
  induction c generalizing u v with
  | nil => rfl
  | cons j c ih =>
    have hj := hc j (by simp)
    have ht := ih (fun i hi => hc i (by simp [hi]))
    rw [pairs,action_append, action,action,action,mirror_even _ _ hj,mirror_odd _ _ hj,
      act_pair,action_sub,distribute,← ht,← ht]
    rfl

private theorem center (t : Nat) :
    action (K (2*t)) [t] (prodF (E 0) (E 0)) =
      prodF (J (evenRows (2*t)) [t]) (J (oddRows (2*t)) []) := by
  have h : (fun i => K (2*t) (od i) t) = fun _ => 0 := by
    funext i
    have e := congrFun (mirror_odd (2*t) t (by omega)) i
    rw [show 2*t-t=t by omega] at e
    omega
  rw [action,action,h]
  funext a b
  rw [act_prod,dzero,Int.mul_zero,Int.add_zero]
  rfl

private theorem join_J (t : Nat) :
    perm (2*t+1) (K (2*t)) =
      distribute (fun u v =>
        J (evenRows (2*t)) u (List.range (t+1)) * J (oddRows (2*t)) v (List.range t))
        (List.range t) [t] [] := by
  let a := List.range (t+1)
  let b := List.range t
  have eq : (List.range (2*t+1)).length = (joinedRows a b).length :=
    (row_order t).length_eq.symm
  have nd := (row_order t).symm.nodup List.nodup_range
  unfold perm
  rw [permOn_perm_rows _ _ (row_order t).symm,← permJ _ _ _ nd eq,jperm _ (col_order t).symm]
  change pull (J _ _) a b = _
  rw [action_pull, action_append, center]
  exact pairs_eval _ a b _ (fun j hj => by rw [List.mem_range] at hj; omega) _ _

/-! ## Finite differences for permanents with repeated columns

Let F(x)=∏_{i∈r} xᵢ. The column differences Δ_v F(x)=F(x+v)-F(x)
commute with translation. Their product over |r| columns is independent
of the base point and equals the permanent. A repeated pair contributes
only three evaluations, with coefficients 1, -2 and 1.
-/

private abbrev Point := Nat → Int
private abbrev Fn := Point → Int

private def shift (x v : Point) : Point := fun i => x i + v i

private def diff (M : Mat) : List Nat → Fn → Fn
  | [], F => F
  | j::c, F => fun x => diff M c F (shift x (col M j)) - diff M c F x

private theorem diff_shift (M : Mat) (c : List Nat) (F : Fn) (x v : Point) :
    diff M c (fun z => F (shift z v)) x = diff M c F (shift x v) := by
  induction c generalizing x with
  | nil => rfl
  | cons j c ih =>
    simp only [diff,ih]
    rw [show shift (shift x (col M j)) v = shift (shift x v) (col M j) by
      funext i; unfold shift; omega]

private theorem diff_lin (M : Mat) (c : List Nat) (F G : Fn) (x : Point) (k : Int) :
    diff M c (fun z => k*F z + G z) x = k*diff M c F x + diff M c G x := by
  induction c generalizing x with
  | nil => rfl
  | cons j c ih => simp only [diff,ih]; grind only

private def rowProd (r : List Nat) (x : Point) : Int := (r.map x).prod

private def cut (u r : List Nat) (v : Point) : Fn :=
  fun z => rowProd u (shift z v) * (rowProd r (shift z v) - rowProd r z)

private theorem cut_cons (u r : List Nat) (v : Point) (i : Nat) :
    cut u (i::r) v =
      fun z => v i * (rowProd u (shift z v) * rowProd r z) + cut (u++[i]) r v z := by
  funext z
  simp only [cut, rowProd, List.map_cons, List.prod_cons, List.map_append,
    List.prod_append, List.map_nil, List.prod_nil, Int.mul_one, shift]
  grind only

private theorem splice (u r : List Nat) (nd : (u++r).Nodup) (v : Point) :
    (fun z => rowProd u (shift z v) * rowProd r z) =
      fun z => rowProd (u++r) (shift z (fun i => if i ∈ u then v i else 0)) := by
  funext z
  unfold rowProd
  rw [List.map_append,List.prod_append]
  congr 2
  · apply List.map_congr_left
    intro i hi
    simp [shift,hi]
  · apply List.map_congr_left
    intro i hi
    have hm : i ∉ u := fun h => (List.nodup_append.mp nd).2.2 i h i hi rfl
    simp [shift,hm]

private theorem diff_zero (M : Mat) (c : List Nat) (x : Point) :
    diff M c (fun _ => 0) x = 0 := by
  induction c generalizing x with
  | nil => rfl
  | cons j c ih => simp only [diff,ih,Int.sub_self]

private theorem diff_step (M : Mat) (j : Nat) (c : List Nat)
    (ih : ∀ r : List Nat, r.Nodup → c.length = r.length → ∀ x,
      diff M c (rowProd r) x = permOn M r c)
    (u r : List Nat) (nd : (u++r).Nodup) (len : c.length+1=(u++r).length)
    (x : Point) :
    diff M c (cut u r (col M j)) x =
      (r.map (fun i => M i j * permOn M (u ++ r.erase i) c)).sum := by
  induction r generalizing u with
  | nil =>
    have hz : cut u [] (col M j) = fun _ => 0 := by funext z; simp [cut,rowProd]
    rw [hz,diff_zero]; rfl
  | cons i r hr =>
    have hin : i ∉ u := fun h => (List.nodup_append.mp nd).2.2 i h i (by simp) rfl
    have hni := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
    have nd' : (u++r).Nodup := by
      have := nd.erase i
      rwa [List.erase_append_right _ hin,List.erase_cons_head] at this
    have len' : c.length=(u++r).length := by simp at len ⊢;omega
    rw [cut_cons,diff_lin,splice _ _ nd',diff_shift,ih _ nd' len',
      hr (u++[i]) (by simpa using nd) (by simpa using len),
      List.map_cons,List.sum_cons,List.erase_cons_head]
    unfold col
    congr 2
    apply List.map_congr_left
    intro a ha
    have hne : i ≠ a := fun e => hni (e ▸ ha)
    rw [List.erase_cons_tail (by simpa using hne),List.append_assoc]
    rfl

private theorem diff_eq (M : Mat) (c r : List Nat) (nd : r.Nodup)
    (len : c.length=r.length) (x : Point) :
    diff M c (rowProd r) x = permOn M r c := by
  induction c generalizing r x with
  | nil =>
    have e : r = [] := by simpa using len.symm
    subst r; rfl
  | cons j c ih =>
    have step := diff_step M j c ih [] r (by simpa using nd)
      (by simpa using len) x
    have f : cut [] r (col M j) =
        fun z => (-1 : Int)*rowProd r z + rowProd r (shift z (col M j)) := by
      funext z
      simp only [cut, rowProd, List.map_nil,List.prod_nil]
      omega
    rw [f, diff_lin,diff_shift] at step
    simp only [List.nil_append] at step
    rw [permOn, ← step]
    simp only [diff]
    omega

private def evalDiff (M : Mat) (F : Fn) : List Nat → Point → Int
  | [], x => F x
  | [j], x => F (shift x (col M j)) - F x
  | j::k::c, x =>
    let y := shift x (col M j)
    if j = k then
      evalDiff M F c (shift y (col M j)) - 2*evalDiff M F c y + evalDiff M F c x
    else evalDiff M F (k::c) y - evalDiff M F (k::c) x

private theorem evalDiff_eq (M : Mat) (F : Fn) (c : List Nat) (x : Point) :
    evalDiff M F c x = diff M c F x := by
  induction c, x using evalDiff.induct M with
  | case1 => rfl
  | case2 => rfl
  | case3 k c x y ha hb hc =>
    rw [evalDiff, ite_eq_left rfl, ha, hb, hc]
    simp only [diff,y]
    omega
  | case4 j k c x y hn ha hb =>
    rw [evalDiff, ite_eq_right hn, ha, hb]
    rfl

def fast (M : Mat) (r c : List Nat) : Int := evalDiff M (rowProd r) c (fun _ => 0)

theorem fast_eq (M : Mat) (r c : List Nat) (nd : r.Nodup) (len : c.length=r.length) :
    fast M r c = permOn M r c := by
  rw [fast,evalDiff_eq,diff_eq M c r nd len]

/-- A square subproblem is evaluated only when its row count matches.
Repeated column indices are intentional. -/
def piece (M : Mat) (t : Nat) (c : List Nat) : Int :=
  if c.length = t then fast M (List.range t) c else 0

private theorem piece_eq (M : Mat) (t : Nat) (c : List Nat) :
    J M c (List.range t) = piece M t c := by
  unfold piece
  split
  · have len : c.length = (List.range t).length := by rw [List.length_range]; assumption
    rw [fast_eq _ _ _ List.nodup_range len, permJ _ _ _ List.nodup_range len]
  · exact degree _ _ _ (by rw [List.length_range]; omega)

/-- Exact reflection formula for every odd order. The last unpaired
column, numbered t, is assigned to the even rows. -/
theorem odd_reduction (t : Nat) :
    perm (2*t+1) (K (2*t)) =
      distribute (fun u v =>
        piece (evenRows (2*t)) (t+1) u * piece (oddRows (2*t)) t v)
        (List.range t) [t] [] := by
  rw [join_J]
  simp only [piece_eq]

def reduced (t : Nat) :=
  distribute (fun u v =>
    piece (evenRows (2*t)) (t+1) u * piece (oddRows (2*t)) t v)
    (List.range t) [t] []

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
theorem order9 : perm 9 (K 8) = -250675200 := by
  rw [odd_reduction 4]
  change reduced 4 = _
  decide +kernel


set_option maxRecDepth 8000 in
set_option maxHeartbeats 18000000 in
theorem order17 : perm 17 (K 16) = 3675745848073184804005233540559011840 := by
  rw [odd_reduction 8]
  change reduced 8 = _
  decide +kernel


theorem valuation5 : Exact (perm 5 (K 4)) 5 := by
  rw [a5_eq]
  exact ⟨0,by decide⟩

theorem valuation9 : Exact (perm 9 (K 8)) 16 := by
  rw [order9]
  exact ⟨-1913,by decide⟩

theorem valuation17 : Exact (perm 17 (K 16)) 35 := by
  rw [order17]
  exact ⟨53489141982182406412979377,by decide⟩

/-- The two branches of the valuation formula studied in Round 11. -/
def oddExponent (k : Nat) : Nat :=
  if k%2=0 then 3*2^k - 3*2^(k/2) - 1 else 3*2^k - 4*2^(k/2)

theorem small_valuation (k : Nat) (lo : 2 ≤ k) (hi : k ≤ 4) :
    Exact (perm (2^k+1) (K (2^k))) (oddExponent k) := by
  have h : k=2 ∨ k=3 ∨ k=4 := by omega
  rcases h with rfl|rfl|rfl
  · exact valuation5
  · exact valuation9
  · exact valuation17

theorem small_nonzero (k : Nat) (lo : 2 ≤ k) (hi : k ≤ 4) :
    perm (2^k+1) (K (2^k)) ≠ 0 := by
  obtain ⟨z,eq⟩ := small_valuation k lo hi
  rw [eq]
  exact Int.mul_ne_zero (Int.pow_ne_zero (by decide)) (by omega)

/-! ## A dyadic bound at every order 2^k + 1 -/

private def hasPower (e : Nat) (f : FunL) : Prop := ∀ l, (2 : Int)^e ∣ f l

private theorem lowerPower {a b : Nat} {z : Int} (le : a ≤ b) (d : (2:Int)^b ∣ z) :
    (2:Int)^a ∣ z := by
  apply Int.dvd_trans _ d
  rw [show b=a+(b-a) by omega, Int.pow_add]
  exact Int.dvd_mul_right _ _

private theorem combine {a b : Nat} {M : Mat} {c d : List Nat}
    (ha : hasPower a (J M c)) (hb : hasPower b (J M d)) :
    hasPower (a+b) (J M (c++d)) := by
  rw [concat]
  suffices aux : ∀ (l : List Nat) (f g : FunL), hasPower a f → hasPower b g →
      (2:Int)^(a+b) ∣ cv f g l from fun l => aux l _ _ ha hb
  intro l
  induction l with
  | nil =>
    intro f g hf hg
    rw [cv, Int.pow_add]
    exact Int.mul_dvd_mul (hf []) (hg [])
  | cons i l ih =>
    intro f g hf hg
    rw [cv]
    exact Int.dvd_add (ih (pre i f) g (fun r => hf (i::r)) hg)
      (ih f (pre i g) hf (fun r => hg (i::r)))

/-- A square block whose rows vary by multiples of 2^(a+1) across each
step of length 2^a has a factor 2^(size-1), also with repeated row labels. -/
theorem dyadic_block (B : Mat) (h : Nat) (hv : ∀ i, Varies (B i) (2^h) 0)
    (r : List Nat) : (2:Int)^(2^h-1) ∣ J B (List.range (2^h)) r := by
  by_cases hr : r.length = 2^h
  · have good (l : List Nat) : (2:Int)^h ∣ moment B (List.range (2^h)) l := by
      apply sumDiv _ (2^h) _ _ (Nat.le_refl _)
      induction l with
      | nil => intro a j _; simp [wt]
      | cons i l ih => exact varProd _ _ _ _ (hv i) ih
    have pos : 0 < r.length := by rw [hr]; exact Nat.pow_pos (by decide)
    have hl := leading B _ h good r (List.length_pos_iff.mp pos) (by omega)
    obtain ⟨z,hz,_⟩ := facAux h (r.length-1) (by omega)
    obtain ⟨u,hu⟩ := good r
    rw [same _ _ _ (by simp [hr]), show 2^h-1=r.length-1 by omega]
    have step := lowerPower (Nat.sub_le r.length 1) hl
    have prod : (2:Int)^(r.length-1) ∣ sf (r.length-1)*moment B (List.range (2^h)) r := by
      exact ⟨z*u,by rw [hu, ← Int.mul_assoc, Int.mul_comm (sf _), hz, Int.mul_assoc]⟩
    simpa only [Int.sub_add_cancel] using Int.dvd_add step prod
  · rw [degree _ _ _ (by simpa using hr)]
    exact Int.dvd_zero _

private theorem block_scale (M B : Mat) (f : Nat → Nat) (c : List Nat) (w : Int)
    (he : ∀ i, ∀ j ∈ c, M i (f j) = w * B i j) :
    J M (c.map f) = sm (w^c.length) (J B c) := by
  induction c with
  | nil => funext r; simp [J,sm]
  | cons j c ih =>
    have hcol : L (col M (f j)) = sm w (L (col B j)) := by
      funext r
      cases r with
      | nil => simp [L,sm]
      | cons i r => cases r <;> simp [L,sm,col,he i j (by simp)]
    rw [List.map_cons, J, J, ← linear, ← linear, hcol, ih (by
      intro i k hk; exact he i k (by simp [hk])),smL,smR,List.length_cons,Int.pow_succ]
    funext r
    simp only [sm]
    grind only

private theorem progression (M : Mat) (h d b n : Nat) (hv : ∀ i, Varies (M i) (n+1) 0)
    (hb : ∀ i, (2:Int)^d ∣ M i b)
    (bound : ∀ j < 2^h, b + 2^d*j ≤ n) :
    hasPower (d*2^h + (2^h-1))
      (J M ((List.range (2^h)).map fun j => b+2^d*j)) := by
  let f (j : Nat) := b+2^d*j
  let B : Mat := fun i j => M i (f j) / (2:Int)^d
  have jump (i a j : Nat) (hj : j+2^a<2^h) :
      (2:Int)^d * 2^(a+0+1) ∣ M i (f (j+2^a)) - M i (f j) := by
    rw [← Int.pow_add, show d+(a+0+1)=d+a+0+1 by omega,
      show f (j+2^a) = f j + 2^(d+a) by
        unfold f; rw [Nat.mul_add,Nat.pow_add,Nat.add_assoc]]
    apply hv i
    have ht := bound _ hj
    rw [Nat.mul_add, ← Nat.pow_add] at ht
    unfold f; omega
  have exactScale (i j : Nat) (hj : j < 2^h) : M i (f j) = (2:Int)^d * B i j := by
    symm
    apply Int.mul_ediv_cancel'
    induction j with
    | zero => simpa [f] using hb i
    | succ j ih =>
      have add := Int.dvd_trans (Int.dvd_mul_right _ _) (jump i 0 j hj)
      simpa only [Nat.pow_zero,Int.sub_add_cancel] using Int.dvd_add add (ih (by omega))
  have vb (i : Nat) : Varies (B i) (2^h) 0 := by
    intro a j hj
    have hj' := jump i a j hj
    rw [exactScale _ _ hj,exactScale i j (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hj),← Int.mul_sub] at hj'
    exact Int.dvd_of_mul_dvd_mul_left (Int.pow_ne_zero (by decide)) hj'
  rw [block_scale M B f _ ((2:Int)^d) (fun i j hj => exactScale i j (List.mem_range.mp hj)),
    List.length_range, ← Int.pow_mul]
  intro r
  rw [Int.pow_add]
  exact Int.mul_dvd_mul (Int.dvd_refl _) (dyadic_block B h vb r)

private theorem split_range (n : Nat) :
    (List.range (2*n)).Perm
      (((List.range n).map fun j => 2*j) ++ ((List.range n).map fun j => 1+2*j)) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, List.range_succ (n := 2*n+1),
        List.range_succ (n := 2*n),List.range_succ (n := n),
        List.map_append,List.map_append,List.map_cons,List.map_cons,List.map_nil,
        show 1+2*n=2*n+1 by omega,← List.append_assoc (as := (List.range n).map _ ++ _)]
    apply List.Perm.append_right
    apply (ih.append_right [2*n]).trans
    rw [List.append_assoc,List.append_assoc]
    apply List.Perm.append_left
    exact List.perm_middle.trans (by rw [List.append_nil]; exact .refl _)

private def multiples (d h : Nat) := (List.range (2^h)).map fun j => 2^d*j

private theorem split_multiples (d h : Nat) :
    (multiples d (h+1)).Perm (multiples (d+1) h ++
      (List.range (2^h)).map fun j => 2^d+2^(d+1)*j) := by
  unfold multiples
  rw [Nat.pow_succ, Nat.mul_comm (2^h)]
  have e := (split_range (2^h)).map (fun j => 2^d*j)
  simpa only [List.map_append,List.map_map, Function.comp_def,Nat.mul_add,
    Nat.mul_one,← Nat.mul_assoc,Nat.pow_succ] using e

private theorem tails (M : Mat) (k p : Nat) (hp : p ≤ k)
    (hv : ∀ i, Varies (M i) (2^k+1) 0)
    (hz : ∀ i, (2:Int)^p ∣ M i 0) (h d : Nat) (hd : d ≤ p) (eq : d+h=k) :
    ∃ e : Nat, e + 2*2^(k-p) + (p-d+1) = (d+3)*2^h ∧
      hasPower e (J M (multiples d h)) := by
  induction h using Nat.strongRecOn generalizing d with
  | ind h ih =>
    by_cases hend : d=p
    · subst d
      refine ⟨p*2^h + (2^h-1), ?_, ?_⟩
      · rw [show k-p = h by omega,Nat.add_mul]
        have : 0 < 2^h := Nat.pow_pos (by decide)
        omega
      · have h0 := progression M h p 0 _ hv hz (by
          intro j hj
          rw [Nat.zero_add,← eq,Nat.pow_add]
          exact Nat.mul_le_mul_left _ (by omega))
        simpa only [multiples,Nat.zero_add] using h0
    cases h with
    | zero => omega
    | succ h =>
      obtain ⟨e,he,he'⟩ := ih h (by omega) (d+1) (by omega) (by omega)
      have pow : 2^d < 2^k := Nat.pow_lt_pow_right (by decide) (by omega)
      have hb (i : Nat) : (2:Int)^(d+1) ∣ M i (2^d) := by
        have v := hv i d 0 (by omega)
        rw [Nat.zero_add,Nat.add_zero] at v
        simpa only [Int.sub_add_cancel] using Int.dvd_add v (lowerPower (by omega) (hz i))
      have odd := progression M h (d+1) (2^d) _ hv hb (by
        intro j hj
        rw [← eq, Nat.pow_add 2 d (h+1), Nat.pow_succ 2 d, Nat.pow_succ 2 h, Nat.mul_assoc,
          show 2^d + 2^d * (2*j) = 2^d * (1+2*j) by rw [Nat.mul_add, Nat.mul_one]]
        apply Nat.mul_le_mul_left; omega)
      refine ⟨e + ((d+1)*2^h+(2^h-1)), ?_, ?_⟩
      · have : 0 < 2^h := Nat.pow_pos (by decide)
        rw [Nat.pow_succ,Nat.add_mul, Nat.add_mul,← Nat.mul_assoc]
        rw [Nat.add_mul,Nat.add_mul] at he
        omega
      · rw [jperm M (split_multiples d h)]
        exact combine he' odd

/-! ## Row weights for dyadic upper indices -/

private theorem row_one (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [binom, ih, binom]

private theorem row_binom_dvd (k i : Nat) : 2^k ∣ binom (2^k) i * i := by
  by_cases h : i ≤ 2^k
  · by_cases hi : i = 0
    · simp [hi]
    · have t := tripleBin (2^k) i 1 1 h (by omega) (by omega) (by decide)
      simp only [row_one, Nat.sub_self, show ∀ n, binom n 0 = 1 from fun n => by rw [binom],
        Nat.mul_one] at t
      exact ⟨_, t.symm⟩
  · rw [bz _ _ (by omega), Nat.zero_mul]
    exact Nat.dvd_zero _

private theorem row_strip {k p x i : Nat} (h : 2^k ∣ x*i) (hp : p ≤ k)
    (hn : ¬2^(k-p) ∣ i) : 2^(p+1) ∣ x := by
  induction k generalizing p x i with
  | zero => simp at hn
  | succ k ih =>
    have hpk : p ≤ k := by
      by_cases e : p = k+1
      · simp [e] at hn
      · omega
    rw [Nat.pow_succ'] at h
    by_cases he : 2 ∣ i
    · obtain ⟨j,rfl⟩ := he
      rw [Nat.mul_left_comm] at h
      rw [show k+1-p = (k-p)+1 by omega, Nat.pow_succ',
        Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hn
      exact ih (Nat.dvd_of_mul_dvd_mul_left (by decide) h) hpk hn
    · have ev := Nat.dvd_trans (Nat.dvd_mul_right _ _) h
      have hx : 2 ∣ x := by
        have hz : (x*i)%2 = 0 := Nat.mod_eq_zero_of_dvd ev
        rw [Nat.mul_mod, show i%2 = 1 by omega, Nat.mul_one] at hz
        omega
      obtain ⟨y,rfl⟩ := hx
      cases p with
      | zero => exact Nat.dvd_mul_right 2 y
      | succ p =>
        rw [Nat.mul_assoc] at h
        rw [Nat.succ_sub_succ_eq_sub] at hn
        rw [Nat.pow_succ']
        exact Nat.mul_dvd_mul_left _ (ih (Nat.dvd_of_mul_dvd_mul_left (by decide) h) (by omega) hn)

/-- Threshold p+1 contributes a factor of two precisely on multiples
of 2^(k-p), including the zero and final rows. -/
private def rowWeight (k : Nat) : Nat → Nat → Int
  | 0, _ => 1
  | p+1, i => (if 2^(k-p) ∣ i then 2 else 1) * rowWeight k p i

private theorem rowWeight_dvd (k p i : Nat) (hp : p ≤ k) :
    (2 : Int)^p ∣ rowWeight k p i * K (2^k) i 0 := by
  induction p with
  | zero => simp
  | succ p ih =>
    by_cases h : 2^(k-p) ∣ i
    · rw [rowWeight, ite_eq_left h, Int.mul_assoc, Int.pow_succ']
      exact Int.mul_dvd_mul_left _ (ih (by omega))
    · apply Int.dvd_mul_of_dvd_right
      have v := row_strip (row_binom_dvd k i) (by omega : p ≤ k) h
      simpa only [K, factors, List.replicate_zero, List.nil_append, Nat.sub_zero,
        coeff_replicate_one, Int.natCast_pow, show ((2:Nat):Int) = 2 by rfl] using
        (Int.natCast_dvd_natCast.mpr v)

private theorem row_threshold (d n : Nat) :
    ((List.range (n+1)).map (fun i => if d ∣ i then (2 : Int) else 1)).prod =
      2^(n/d+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Nat.succ_div]
    by_cases h : d ∣ n+1
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ite_eq_left h, Int.mul_one]
      rw [Int.pow_succ 2 (n/d+1)]
    · simp [h]

private theorem row_prod_split (l : List Nat) (f g : Nat → Int) :
    (l.map (fun i => f i * g i)).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    ac_rfl

private theorem rowWeight_prod (k p : Nat) (hp : p ≤ k) :
    ((List.range (2^k+1)).map (rowWeight k p)).prod = (2:Int)^(2^p+p-1) := by
  induction p with
  | zero =>
    have aux (l : List Nat) : (l.map (rowWeight k 0)).prod = 1 := by
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.map_cons, List.prod_cons, ih, rowWeight, Int.mul_one]
    rw [aux]
    rfl
  | succ p ih =>
    have he : rowWeight k (p+1) = fun i =>
        (if 2^(k-p) ∣ i then (2 : Int) else 1) * rowWeight k p i := by
      funext i
      rw [rowWeight]
    have hdiv : 2^k/2^(k-p) = 2^p := by
      have eq : 2^k = 2^p*2^(k-p) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      rw [eq, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
    have pos : 0 < 2^p := Nat.pow_pos (by decide)
    rw [he, row_prod_split, row_threshold, hdiv, ih (by omega), ← Int.pow_add,
      show 2^p+1+(2^p+p-1) = 2^(p+1)+(p+1)-1 by rw [Nat.pow_succ]; omega]

private theorem weighted_perm (M : Mat) (a : Nat → Int) (n : Nat) :
    perm n (fun i j => a i * M i j) = ((List.range n).map a).prod * perm n M := by
  unfold perm
  rw [transposed _ _ _ List.nodup_range List.nodup_range rfl,
      transposed M _ _ List.nodup_range List.nodup_range rfl]
  exact scaleCol (fun i j => M j i) _ _ _

/-- Any cutoff p between 0 and k is valid. The strongest bound results
from taking p to be k/2 rounded up. -/
theorem odd_divisibility (k p : Nat) (hp : p ≤ k) :
    (2:Int)^(3*2^k - 2*2^(k-p) - 2^p - p) ∣ perm (2^k+1) (K (2^k)) := by
  let M : Mat := fun i j => rowWeight k p i * K (2^k) i j
  have hv (i : Nat) : Varies (M i) (2^k+1) 0 := by
    apply varProd _ _ _ _ _ (kVar _ _)
    intro a j _
    simp
  have hz (i : Nat) : (2:Int)^p ∣ M i 0 := rowWeight_dvd k p i hp
  obtain ⟨e,he,he'⟩ := tails M k p hp hv hz k 0 (by omega) (by omega)
  simp [multiples] at he'
  have final : hasPower p (J M [2^k]) := by
    have hb (i : Nat) : (2:Int)^p ∣ M i (2^k) := by
      have v := hv i k 0 (by omega)
      rw [Nat.zero_add] at v
      simpa only [Int.sub_add_cancel] using Int.dvd_add (lowerPower (by omega) v) (hz i)
    have t := progression M 0 p (2^k) _ hv hb (by simp)
    simpa only [Nat.pow_zero,List.range_succ,List.range_zero,List.nil_append,
      List.map_cons,List.map_nil,Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.sub_self] using t
  have x := combine he' final
  rw [← List.range_succ] at x
  have y : (2:Int)^(e+p) ∣ perm (2^k+1) M := by
    unfold perm
    rw [← permJ _ _ _ List.nodup_range rfl]
    exact x _
  unfold M at y
  rw [weighted_perm,rowWeight_prod _ _ hp] at y
  have hp0 : 0 < 2^p := Nat.pow_pos (by decide)
  by_cases h : 2^p+p-1 ≤ e+p
  · apply Int.dvd_of_mul_dvd_mul_left (show (2:Int)^(2^p+p-1) ≠ 0 from Int.pow_ne_zero (by decide))
    rw [← Int.pow_add]
    exact lowerPower (by omega) y
  · rw [show 3*2^k-2*2^(k-p)-2^p-p=0 by omega]
    simp

theorem even_exponent_bound (a : Nat) :
    (2:Int)^(3*2^(2*a)-3*2^a-a) ∣ perm (2^(2*a)+1) (K (2^(2*a))) := by
  have v := odd_divisibility (2*a) a (by omega)
  rw [show 2*a-a=a by omega] at v
  exact lowerPower (by omega) v

theorem odd_exponent_bound (a : Nat) :
    (2:Int)^(3*2^(2*a+1)-4*2^a-(a+1)) ∣ perm (2^(2*a+1)+1) (K (2^(2*a+1))) := by
  have v := odd_divisibility (2*a+1) (a+1) (by omega)
  rw [show 2*a+1-(a+1)=a by omega,Nat.pow_succ 2 a] at v
  exact lowerPower (by omega) v


/-! ## Parity of a normalized permanent on a dyadic interval

Write the vectors as functions `M i` of the dyadic index. The recursion below
replaces one initial value by the corresponding half-difference in all possible
ways. It works even when some of the initial values are even.
-/

def slopeTerm (M G : Mat) : List Nat → Int
  | [] => 0
  | i :: l => G i 0 * wt M l 0 + M i 0 * slopeTerm M G l

private theorem productSlope (M G : Mat) (n : Nat) (hn : 1 < n)
    (v : ∀ i, Slope (M i) (G i) n) (l : List Nat) :
    ∃ g, Slope (wt M l) g n ∧ ∃ z : Int, g 0 = slopeTerm M G l + 2*z := by
  induction l with
  | nil =>
    refine ⟨fun _ => 0, ⟨?_, ?_⟩, 0, rfl⟩
    · intro a j _; simp
    · intro j _; simp [wt]
  | cons i l ih =>
    obtain ⟨g,w,z,hz⟩ := ih
    have h := v i
    refine ⟨fun j => G i j * wt M l (j+1) + M i j * g j, ⟨?_, ?_⟩, ?_⟩
    · have g1 := varProd (G i) (fun j => wt M l (j+1)) _ _ h.1 (by
        intro m j e
        dsimp
        rw [show j+2^m+1=j+1+2^m by omega]
        exact varied w m (j+1) (by omega))
      have g2 := varProd (M i) g _ _ (by intro m j e; exact varied h m j (by omega)) w.1
      intro m j e
      obtain ⟨x,hx⟩ := g1 m j e
      obtain ⟨y,hy⟩ := g2 m j e
      exact ⟨x+y, by dsimp at *; rw [Int.mul_add,←hx,←hy]; omega⟩
    · intro j e
      change M i (j+1) * wt M l (j+1) - M i j * wt M l j = _
      have := h.2 j e
      have := w.2 j e
      grind only
    · refine ⟨G i 0 * g 0 + M i 0 * z, ?_⟩
      have := w.2 0 hn
      rw [slopeTerm]
      grind only

theorem dyadic_moment (M G : Mat) (h : Nat) (pos : 1 ≤ h)
    (v : ∀ i, Slope (M i) (G i) (2^h)) (l : List Nat) :
    ∃ z : Int, moment M (List.range (2^h)) l =
      2^h * (wt M l 0 + slopeTerm M G l + 2*z) := by
  have hn : 2 ≤ 2^h := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) pos
  obtain ⟨g,w,z,hz⟩ := productSlope M G _ hn v l
  obtain ⟨y,hy⟩ := momentSlope w h pos (Nat.le_refl _)
  change moment M (List.range (2^h)) l = _ at hy
  exact ⟨z+y, by rw [hy,hz]; grind only⟩

/-- A list of vector labels can have repetitions. The congruence is
expressed with an integer witness so it also proves the divisibility. -/
theorem dyadic_parity (M G : Mat) (h : Nat) (pos : 1 ≤ h)
    (v : ∀ i, Slope (M i) (G i) (2^h)) (l : List Nat) (sz : l.length = 2^h) :
    ∃ z : Int, J M (List.range (2^h)) l =
      2^(2^h-1) * (wt M l 0 + slopeTerm M G l + 2*z) := by
  have hn : 2 ≤ 2^h := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) pos
  have good (r : List Nat) : (2:Int)^h ∣ moment M (List.range (2^h)) r := by
    obtain ⟨x,hx⟩ := dyadic_moment M G h pos v r
    exact ⟨_,hx⟩
  obtain ⟨y,hy⟩ := leading M _ h good l (by intro hl; rw [hl] at sz; simp at sz; omega) (by omega)
  obtain ⟨x,hx⟩ := dyadic_moment M G h pos v l
  obtain ⟨a,ha,pa⟩ := facAux h (2^h-1) (by omega)
  have o := pa.mp (by omega)
  have oz : a = 2*(a/2)+1 := by omega
  have ep : (2:Int)^(2^h) = 2^(2^h-1)*2 := by
    conv => lhs; rw [show (2:Nat)^h=2^h-1+1 by omega,Int.pow_succ]
  rw [←same _ _ _ (by simp [sz]),sz,hx,ep,←Int.mul_assoc,Int.mul_comm (sf _),ha] at hy
  exact ⟨y+a*x+a/2*(wt M l 0 + slopeTerm M G l), by grind only⟩

/-- Here `M j` is the j-th column. The hypotheses only inspect the square. -/
theorem dyadic_column_parity (M G : Mat) (h : Nat) (pos : 1 ≤ h)
    (v : ∀ j, j < 2^h → Slope (M j) (G j) (2^h)) :
    ∃ z : Int, perm (2^h) (fun i j => M j i) =
      2^(2^h-1) * (wt M (List.range (2^h)) 0 + slopeTerm M G (List.range (2^h)) + 2*z) := by
  let n := 2^h
  let r := List.range n
  let B : Mat := fun j => M (j%n)
  let H : Mat := fun j => G (j%n)
  have w (j) : Slope (B j) (H j) n := v _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  have e (l : List Nat) (hl : ∀ j ∈ l, j < n) :
      wt B l 0 = wt M l 0 ∧ slopeTerm B H l = slopeTerm M G l := by
    induction l with
    | nil => exact ⟨rfl,rfl⟩
    | cons j l ih =>
      obtain ⟨a,b⟩ := ih (by intro i hi; exact hl i (List.mem_cons_of_mem _ hi))
      have u := Nat.mod_eq_of_lt (hl j (by simp))
      change B j 0 * wt B l 0 = M j 0 * wt M l 0 ∧ _
      rw [slopeTerm,slopeTerm,a,b]
      simp [B,H,u]
  have nd : r.Nodup := List.nodup_range
  have eq : permOn B r r = permOn M r r := by
    apply congrP
    intro i hi j _
    exact congrArg (fun t => M t j) (Nat.mod_eq_of_lt (List.mem_range.mp hi))
  obtain ⟨a,b⟩ := e r (fun _ hj => List.mem_range.mp hj)
  obtain ⟨z,hz⟩ := dyadic_parity B H h pos w r List.length_range
  rw [permJ _ _ _ nd rfl,eq,transposed _ _ _ nd nd rfl,a,b] at hz
  exact ⟨z,hz⟩

private theorem wt_even (M : Mat) (l : List Nat) {i : Nat}
    (hi : i ∈ l) (ei : 2 ∣ M i 0) : 2 ∣ wt M l 0 := by
  induction l with
  | nil => simp at hi
  | cons x l ih =>
    change 2 ∣ M x 0 * wt M l 0
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Int.dvd_mul_of_dvd_left ei
    · exact Int.dvd_mul_of_dvd_right (ih hi)

private theorem slopeTerm_even (M G : Mat) (l : List Nat) {i j : Nat}
    (hi : i ∈ l) (hj : j ∈ l) (ne : i ≠ j) (ei : 2 ∣ M i 0) (ej : 2 ∣ M j 0) :
    2 ∣ slopeTerm M G l := by
  induction l with
  | nil => simp at hi
  | cons x l ih =>
    rw [slopeTerm]
    rcases List.mem_cons.mp hi with eq | hi
    · subst x
      have hj' := (List.mem_cons.mp hj).resolve_left (Ne.symm ne)
      exact Int.dvd_add (Int.dvd_mul_of_dvd_right (wt_even M l hj' ej))
        (Int.dvd_mul_of_dvd_left ei)
    · apply Int.dvd_add (Int.dvd_mul_of_dvd_right (wt_even M l hi ei))
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Int.dvd_mul_of_dvd_left ej
      · exact Int.dvd_mul_of_dvd_right (ih hi hj)

/-- Two distinct columns starting at even values give an extra factor of two. -/
theorem dyadic_two_even_columns (M G : Mat) (h : Nat) (pos : 1 ≤ h)
    (v : ∀ j, j < 2^h → Slope (M j) (G j) (2^h))
    (i j : Nat) (hi : i < 2^h) (hj : j < 2^h) (ne : i ≠ j)
    (ei : 2 ∣ M i 0) (ej : 2 ∣ M j 0) :
    (2:Int)^(2^h) ∣ perm (2^h) (fun u t => M t u) := by
  obtain ⟨z,hz⟩ := dyadic_column_parity M G h pos v
  have a := wt_even M _ (List.mem_range.mpr hi) ei
  have b := slopeTerm_even M G _ (List.mem_range.mpr hi) (List.mem_range.mpr hj) ne ei ej
  have hn : 2 ≤ 2^h := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) pos
  have ep : (2:Int)^(2^h) = 2^(2^h-1)*2 := by
    conv => lhs; rw [show (2:Nat)^h=2^h-1+1 by omega,Int.pow_succ]
  rw [ep,hz]
  exact Int.mul_dvd_mul_left _ (Int.dvd_add (Int.dvd_add a b) ⟨z,rfl⟩)

/-! ## Coefficients for the general valuation problem

Expanding in powers of -2 separates the row and column variables.
All denominators in the normalized expansion are cleared in the statements.
-/

def atom (N i j r : Nat) : Int :=
  (-2:Int)^r * binom j r * binom (N-r) (i-r)

private theorem newton_tail (N i j : Nat) :
    S (atom N i j) (i+1) =
      (binom N i : Int) + S (fun r => atom N i j (r+1)) i := by
  unfold S
  rw [List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons]
  simp only [atom, Int.pow_zero, binom, Nat.sub_zero, Int.natCast_one, Int.one_mul,
    Function.comp_def]

private theorem newton_step (N i j : Nat) :
    S (atom (N+1) (i+1) (j+1)) (i+1+1) =
      S (atom (N+1) (i+1) j) (i+1+1) + -2 * S (atom N i j) (i+1) := by
  have e (r : Nat) :
      atom (N+1) (i+1) (j+1) (r+1) =
        atom (N+1) (i+1) j (r+1) + -2 * atom N i j r := by
    simp only [atom, binom, Int.natCast_add, Nat.succ_sub_succ_eq_sub, Int.pow_succ]
    grind only
  rw [newton_tail,newton_tail _ _ j, Int.add_assoc]
  unfold S
  rw [← sum_map_mul_left_int, ← sum_map_add_int]
  simp only [e]

/-- Newton expansion of K using binomial coefficients and powers of −2. -/
theorem kernel_expansion (N i j : Nat) (hi : i ≤ N) (hj : j ≤ N) :
    K N i j = S (atom N i j) (i+1) := by
  induction i generalizing N j with
  | zero =>
    have aux (l : List Int) : coeff l 1 = 1 := by
      induction l with
      | nil => rfl
      | cons i l ih => rw [coeff,c0]; simp [ih]
    simp [K,aux,S,atom,binom]
  | succ i ih =>
    cases N with
    | zero => omega
    | succ N =>
      induction j with
      | zero =>
        have z : (fun r => atom (N+1) (i+1) 0 (r+1)) = fun _ => 0 := by
          funext r; simp [atom,binom]
        rw [newton_tail,z]
        have sz (n : Nat) : S (fun _ => 0) n = 0 := by
          induction n with
          | zero => rfl
          | succ n t => rw [stepS,t];rfl
        simp [K,factors,coeff_replicate_one,sz]
      | succ j ij =>
        have hs := kStep N i j (by omega)
        rw [ih N j (by omega) (by omega),ij (by omega)] at hs
        rw [newton_step]; omega

private theorem pick_one (i r : Nat) (hr : 0 < r) :
    r * binom i r = i * binom (i-1) (r-1) := by
  by_cases hi : r ≤ i
  · have e := tripleBin i r 1 1 (by omega) (by omega) (by omega) (by decide)
    simp only [binom, Nat.sub_self, Nat.mul_one] at e
    rw [row_one,row_one] at e
    rw [Nat.mul_comm]; simpa using e.symm
  · cases i with
    | zero => rw [bz 0 r hr]; simp
    | succ i => rw [bz (i+1) r (by omega),Nat.add_sub_cancel,bz i (r-1) (by omega)];simp

/-- The r-th normalized coefficient has denominator 2r C(N-1,r-1)
and numerator (-2)^r. The identity also handles j=0. -/
theorem kernel_atom (N i j r : Nat) (hr : 0 < r) (hri : r ≤ i) (hi : i ≤ N) :
    (N:Int) * (2*r*binom (N-1) (r-1)) * atom N i j r =
      (binom N i:Int) * 2*i*j * (-2:Int)^r * binom (i-1) (r-1) * binom (j-1) (r-1) := by
  have e := tripleBin N i r r hi (by omega) hri (by omega)
  have one (n : Nat) : binom n n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [binom,ih,bz n (n+1) (by omega)]
  simp only [one, Nat.sub_self, show ∀ n, binom n 0 = 1 by intros; rw [binom], Nat.mul_one] at e
  have law :
      N * (2*r*binom (N-1) (r-1)) * (binom j r * binom (N-r) (i-r)) =
        binom N i * 2*i*j * binom (i-1) (r-1) * binom (j-1) (r-1) := by
    calc
      _ = 2 * (N*binom (N-1) (r-1)) * (r*binom j r) * binom (N-r) (i-r) := by ac_rfl
      _ = 2 * (r*binom N r) * (j*binom (j-1) (r-1)) * binom (N-r) (i-r) := by
        rw [pick_one N r hr,pick_one j r hr]
      _ = 2 * r * (binom N r*binom (N-r) (i-r)) * (j*binom (j-1) (r-1)) := by ac_rfl
      _ = 2 * (r*binom i r) * binom N i * (j*binom (j-1) (r-1)) := by rw [e];ac_rfl
      _ = _ := by rw [pick_one i r hr]; ac_rfl
  have h := congrArg (fun x : Nat => (x:Int)) law
  simp only [Int.natCast_mul,show ((2:Nat):Int)=2 by rfl] at h
  unfold atom
  grind only

private theorem negpow_exact (r : Nat) : Exact ((-2:Int)^r) r := by
  induction r with
  | zero => exact ⟨0,rfl⟩
  | succ r ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨-u-1,by rw [Int.pow_succ,hu,Int.pow_succ];grind only⟩

/-- For N = 2^k and v = v₂(r), the quotient defining the
coefficient d_r is 2^(r−1−v) times an odd-over-odd fraction. -/
theorem kernel_coefficient (k r v : Nat) (hr : 0 < r) (le : r ≤ 2^k)
    (hv : Exact (r:Int) v) :
    ∃ x y : Int,
      (-2:Int)^r = 2^(v+1) * (2^(r-1-v) * (2*x+1)) ∧
      2*(r:Int)*binom (2^k-1) (r-1) = 2^(v+1)*(2*y+1) := by
  have d : 2^v ∣ r := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.natCast_pow,show ((2:Nat):Int)=2 by rfl]
    obtain ⟨z,hz⟩ := hv
    exact ⟨_,hz⟩
  have lt := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=v)) (Nat.le_of_dvd hr d)
  obtain ⟨x,hx⟩ := negpow_exact r
  obtain ⟨z,hz⟩ := hv
  have hi := binOdd k (r-1) (by omega)
  obtain ⟨w,hw⟩ : ∃ w : Int, (binom (2^k-1) (r-1):Int) = 2*w+1 :=
    ⟨(binom (2^k-1) (r-1):Int)/2, by omega⟩
  refine ⟨x, 2*z*w+z+w, ?_, ?_⟩
  · rw [← Int.mul_assoc, ← Int.pow_add, show v+1+(r-1-v)=r by omega,hx]
  · rw [hz,hw, Int.pow_succ]
    grind only


/-! ## Matrices of rank at most one modulo two -/

/-- Vanishing of every 2×2 minor modulo two makes every two-column
permanent even. Splitting the columns into pairs gives the stated bound. -/
theorem pair_divisibility (M : Mat)
    (minor : ∀ i j u v, 2 ∣ M i u * M j v - M i v * M j u)
    (c r : List Nat) : (2:Int)^(c.length/2) ∣ J M c r := by
  suffices h : hasPower (c.length/2) (J M c) from h r
  clear r
  have aux (c : List Nat) (ih : ∀ l : List Nat, l.length < c.length →
      hasPower (l.length/2) (J M l)) : hasPower (c.length/2) (J M c) := by
    match c with
    | [] | [_] => intro r; simp
    | u::v::l =>
      have hp : hasPower 1 (J M [u,v]) := by
        intro r
        by_cases hl : r.length = 2
        · obtain ⟨i,j,rfl⟩ : ∃ i j, r = [i,j] := by
            cases r with
            | nil => simp at hl
            | cons i t =>
              cases t with
              | nil => simp at hl
              | cons j t =>
                have : t = [] := by simpa using hl
                exact ⟨_,_,by rw [this]⟩
          have e := minor i j u v
          simp only [J, D, pre, E, List.length_nil, col,
            Int.pow_one, ite_true, Int.mul_one,Int.add_zero]
          rw [Int.mul_comm (M j u)]
          omega
        · rw [degree M _ _ (by simpa using hl)]; simp
      rw [show (u::v::l).length/2 = 1+l.length/2 by simp; omega]
      exact combine hp (ih l (by simp; omega))
  induction c using WellFounded.induction (measure (fun l : List Nat => l.length)).wf with
  | h c ih => exact aux c ih

theorem rank_one_bound (M : Mat) (a b : Nat → Int)
    (h : ∀ i j, 2 ∣ M i j - a i * b j) (n : Nat) :
    (2:Int)^(n/2) ∣ perm n M := by
  have minor (i j u v : Nat) : 2 ∣ M i u * M j v - M i v * M j u := by
    obtain ⟨x,hx⟩ := h i u
    obtain ⟨y,hy⟩ := h j v
    obtain ⟨z,hz⟩ := h i v
    obtain ⟨w,hw⟩ := h j u
    exact ⟨x*M j v + a i*b u*y - z*M j u - a i*b v*w,by grind only⟩
  have e := pair_divisibility M minor (List.range n) (List.range n)
  rwa [permJ _ _ _ List.nodup_range rfl, List.length_range] at e


/-! ## Elementary symmetric gain for the high labels

The coefficient convention in `Krawtchouk` shifts degrees by one.
For a label x, `marked l t x` computes the contribution from selections
of size t containing that occurrence of x, as a polynomial in x. -/

def elementary (n t : Nat) : Int :=
  coeff ((List.range n).map (fun j : Nat => (j:Int)+1)) (t+1)

private def marked (l : List Int) : Nat → Int → Int
  | 0, _ => 0
  | t+1, x => x * (coeff l (t+1) - marked l t x)

private theorem marked_cons (a : Int) (l : List Int) (t : Nat) (x : Int) :
    marked (a::l) (t+1) x = marked l (t+1) x + a * marked l t x := by
  induction t with
  | zero => simp [marked,coeff,c0]
  | succ t ih =>
    rw [marked,coeff,ih,marked.eq_2 l x (t+1),marked.eq_2 l x t]
    grind only

private theorem marked_zero (l : List Int) : (l.map (marked l 0)).sum = 0 := by
  have aux (s : List Int) : (s.map (marked l 0)).sum = 0 := by
    induction s with
    | nil => rfl
    | cons x s ih => rw [List.map_cons,List.sum_cons,ih,marked]; rfl
  exact aux l

private theorem marked_sum (l : List Int) (t : Nat) :
    (l.map (marked l t)).sum = (t:Int) * coeff l (t+1) := by
  induction l generalizing t with
  | nil => cases t <;> simp [coeff]
  | cons a l ih =>
    cases t with
    | zero => rw [marked_zero]; simp
    | succ t =>
      rw [List.map_cons,List.sum_cons,
        show marked (a::l) (t+1) = (fun x => marked l (t+1) x + a * marked l t x)
          from funext (marked_cons a l t),
        sum_map_add_int,sum_map_mul_left_int,ih,ih,coeff,Int.natCast_succ]
      dsimp only
      rw [marked.eq_2 l a t]
      grind only

private theorem marked_diff (l : List Int) (t : Nat) (x d : Int) :
    d ∣ marked l t (x+d) - marked l t x := by
  induction t with
  | zero => simp [marked]
  | succ t ih =>
    obtain ⟨z,hz⟩ := ih
    rw [marked,marked.eq_2 l x t]
    exact ⟨coeff l (t+1)-marked l t (x+d)-x*z, by grind only⟩

/-- The marked sum counts each degree-t term t times. Doubling the
polynomial makes its variation strong enough for the dyadic sum lemma. -/
theorem elementary_weighted (m t : Nat) :
    (2:Int)^(m-1) ∣ (t:Int) * elementary (2^m) t := by
  let l := (List.range (2^m)).map (fun j : Nat => (j:Int)+1)
  have v : Varies (fun j => 2 * marked l t ((j:Int)+1)) (2^m) 0 := by
    intro a j _
    obtain ⟨z,hz⟩ := marked_diff l t ((j:Int)+1) (2^a)
    simp only [Int.natCast_add,Int.natCast_pow,show ((2:Nat):Int)=2 from rfl,Nat.add_zero,Int.pow_succ]
    rw [show (j:Int)+2^a+1=j+1+2^a by omega]
    exact ⟨z, by grind only⟩
  have s := sumDiv _ _ v m (Nat.le_refl _)
  unfold S at s
  rw [sum_map_mul_left_int] at s
  have e : (l.map (marked l t)).sum =
      ((List.range (2^m)).map (fun j : Nat => marked l t ((j:Int)+1))).sum := by
    unfold l; rw [List.map_map]; rfl
  rw [←e,marked_sum] at s
  change (2:Int)^(m-1) ∣ (t:Int) * coeff l (t+1)
  cases m with
  | zero => simp
  | succ m =>
    obtain ⟨z,hz⟩ := s
    rw [Int.pow_succ,Int.mul_right_comm] at hz
    exact ⟨z,by rw [Nat.add_sub_cancel]; omega⟩

private theorem cancel_odd_factor (m : Nat) (x z : Int)
    (h : (2:Int)^m ∣ (2*z+1)*x) : (2:Int)^m ∣ x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    obtain ⟨y,hy⟩ := h
    rw [Int.pow_succ,Int.mul_right_comm] at hy
    have hx : x = 2 * (x/2) := by
      rw [Int.add_mul,Int.one_mul,Int.mul_assoc] at hy
      omega
    have hx' : (2*z+1)*(x/2) = 2^m*y := by
      apply Int.eq_of_mul_eq_mul_left (by decide : (2:Int) ≠ 0)
      rw [Int.mul_left_comm,←hx,hy,Int.mul_comm _ 2]
    obtain ⟨w,hw⟩ := ih (x/2) ⟨y,hx'⟩
    exact ⟨w,by rw [Int.pow_succ]; grind only⟩

/-- Remove the exact power of two contributed by the degree. Natural
subtraction truncates at zero for degrees of high valuation. -/
theorem elementary_gain (m t v : Nat) (ex : Exact (t:Int) v) :
    (2:Int)^(m-1-v) ∣ elementary (2^m) t := by
  by_cases hv : v ≤ m-1
  · obtain ⟨z,hz⟩ := ex
    obtain ⟨w,hw⟩ := elementary_weighted m t
    refine cancel_odd_factor _ _ z ⟨w,?_⟩
    apply Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (m:=v) (by decide : (2:Int) ≠ 0))
    rw [←Int.mul_assoc,←hz,hw,←Int.mul_assoc,←Int.pow_add,Nat.add_sub_of_le hv]
  · rw [show m-1-v=0 by omega]; simp

/-! ## Binary bounds for separating terms in the parity expansion

Here q+1 counts the constant matches, l the even-even matches, and d
counts the number of omitted odd and low even indices on one side.
The term l/2 uses the rank-one bound. Natural-number inequalities below
have all negative contributions moved to the other side.
-/

def bits (n : Nat) : Nat :=
  if n=0 then 0 else bits (n/2) + n%2
termination_by n
decreasing_by omega

private theorem bits_half (n : Nat) : bits n = bits (n/2) + n%2 := by
  by_cases h : n=0
  · subst n; rfl
  · rw [bits,ite_eq_right h]

private theorem bits_pos (n : Nat) (hn : 0 < n) : 1 ≤ bits n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [bits_half]
    by_cases h : n/2=0
    · omega
    · have := ih (n/2) (by omega) (by omega); omega

private theorem bits_step (n : Nat) : bits (n+1) ≤ bits n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [bits_half (n+1),bits_half n]
    by_cases h : n%2=0
    · rw [show (n+1)/2=n/2 by omega];omega
    · rw [show (n+1)/2=n/2+1 by omega]
      have := ih (n/2) (by omega);omega

private theorem bits_add (n d : Nat) : bits (n+d) ≤ bits n + d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [← Nat.add_assoc]
    have := bits_step (n+d)
    omega

private theorem bits_pow_add (h n : Nat) : bits (2^h+n) ≤ 1 + bits n := by
  induction h generalizing n with
  | zero =>
    rw [Nat.pow_zero,Nat.add_comm 1 n,Nat.add_comm 1]
    exact bits_step _
  | succ h ih =>
    rw [bits_half, bits_half n, Nat.pow_succ,show (2^h*2+n)/2=2^h+n/2 by omega]
    have := ih (n/2)
    omega

private theorem bits_low (h n : Nat) (hn : n < 2^h) : bits n ≤ h := by
  induction h generalizing n with
  | zero =>
    rw [Nat.pow_zero] at hn
    rw [show n=0 by omega,bits];decide
  | succ h ih =>
    rw [Nat.pow_succ] at hn
    rw [bits_half]
    have := ih (n/2) (by omega);omega

private theorem bits_high (h n : Nat) (hn : n ≤ 2^h) (hh : 1 ≤ h) : bits n ≤ h := by
  rcases Nat.eq_or_lt_of_le hn with he|hl
  · subst n
    have := bits_pow_add h 0
    rw [Nat.add_zero,show bits 0=0 by rw [bits];decide] at this
    omega
  · exact bits_low h n hl

private theorem bits_le (n : Nat) (hn : 1 ≤ n) : bits (n+1) ≤ n := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [show n+1+1=2+n by omega]
    have := bits_add 2 n
    rw [show bits 2 = 1 by rw [bits,bits,bits];decide] at this
    omega

private theorem bits_shift (v n : Nat) : bits (2^v*n) = bits n := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Nat.pow_succ',bits_half, Nat.mul_assoc,
      show 2*(2^v*n)/2 = 2^v*n by omega,show 2*(2^v*n)%2=0 by omega, Nat.add_zero,ih]

private theorem bit_gain (h n v : Nat) (hn : n < 2^h) (d : 2^v ∣ n) :
    bits n ≤ h-v := by
  obtain ⟨z,rfl⟩ := d
  rw [bits_shift]
  apply bits_low
  apply Nat.lt_of_mul_lt_mul_left (a:=2^v)
  rw [← Nat.pow_add]
  exact Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega))

private theorem valuation_info (n v : Nat) (h : Exact (n:Int) v) :
    2^v ∣ n ∧ v < n := by
  obtain ⟨z,hz⟩ := h
  have d : 2^v ∣ n := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.natCast_pow,show ((2:Nat):Int)=2 by rfl]
    exact ⟨_,hz⟩
  have p : (n:Int) ≠ 0 := by
    rw [hz]
    exact Int.mul_ne_zero (Int.pow_ne_zero (by decide)) (by omega)
  exact ⟨d,Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_of_dvd (by omega) d)⟩

/-- For even k, the groups below q=2^a already lose at least one
bit using just the high-label gain from one side. -/
theorem separate_even_low (a q d v : Nat) (ha : 1 ≤ a) (hq : q < 2^a)
    (hv : Exact ((2^a-q+d:Nat):Int) v) :
    bits (q+1) ≤ (2^a-q) + d + (a-1-v) := by
  have := (valuation_info _ _ hv).2
  have := bits_high a (q+1) (by omega) ha
  omega

/-- Above the available number L of high labels, at least q−L omissions
are needed on each side. This proves both tail estimates of Section 6. -/
theorem separate_large (h q l : Nat) (hq : 2^h < q) :
    bits (q+1) + 1 ≤ (q-2^h) + 1 + bits (q+l) ∧
    bits (q+1) + 2 ≤ 2*(q-2^h) + 1 + bits (q+l) := by
  have ph : 0 < 2^h := Nat.pow_pos (by decide)
  have a := bits_pos (q+l) (by omega)
  have b := bits_pow_add h (q-2^h+1)
  rw [show 2^h+(q-2^h+1)=q+1 by omega] at b
  have c := bits_le (q-2^h) (by omega)
  omega

def penalty (a d v : Nat) := d + min (a-1) (a-v)

private theorem penalty_bound (a q d v : Nat) (ha : 2 ≤ a)
    (hp : 1 ≤ q) (hq : q < 2^(a+1)) (hn : q ≠ 2^a) (hd : d ≤ q)
    (hv : Exact ((2^(a+1)-q+d:Nat):Int) v) :
    1 ≤ penalty a d v ∧ bits (q+1) ≤ penalty a d v + 2 := by
  let t := 2^(a+1)-q+d
  have ht : t ≤ 2^(a+1) := by unfold t;omega
  obtain ⟨div,pos⟩ := valuation_info t v hv
  have le : v ≤ a+1 := by
    apply Classical.byContradiction
    intro h
    have := Nat.pow_lt_pow_right (by decide : 1<2) (show a+1<v by omega)
    have := Nat.le_of_dvd (show 0<t by omega) div
    omega
  unfold penalty
  constructor
  · by_cases h : d=0
    · subst d
      by_cases h : a ≤ v
      · have b := Nat.dvd_trans (Nat.pow_dvd_pow 2 h) div
        obtain ⟨w,hw⟩ := b
        unfold t at hw
        rw [Nat.pow_succ] at hq hw
        rcases (show w=0 ∨ w=1 ∨ 2 ≤ w by omega) with hw'|hw'|hw'
        · rw [hw',Nat.mul_zero] at hw; omega
        · rw [hw',Nat.mul_one] at hw; omega
        · have := Nat.mul_le_mul_left (2^a) hw'; omega
      · omega
    · omega
  · have e : 2^(a+1) = t + (q-d) := by unfold t;omega
    have dv := Nat.dvd_sub (Nat.pow_dvd_pow 2 le) div
    rw [e, Nat.add_sub_cancel_left] at dv
    have hm := bit_gain (a+1) (q-d) v (by omega) dv
    have b := bits_step (q-d)
    have c := bits_add (q-d+1) d
    rw [show q-d+1+d=q+1 by omega] at c
    by_cases h : v=0
    · have := bits_high (a+1) (q+1) (by omega) (by omega)
      omega
    · omega

/-- For odd k≥5, every interior q except 2^a loses at least two
bits. Both sides include their respective high-label gains. -/
theorem separate_odd_interior (a q l d v d' v' : Nat) (ha : 2 ≤ a)
    (hp : 1 ≤ q) (hq : q < 2^(a+1)) (hn : q ≠ 2^a) (hd : d ≤ q) (hd' : d' ≤ q)
    (hv : Exact ((2^(a+1)-q+d:Nat):Int) v)
    (hv' : Exact ((2^(a+1)-q+d':Nat):Int) v') :
    bits (q+1) + 2 ≤ 1 + bits (q+l) + penalty a d v + penalty a d' v' + l/2 := by
  have h := penalty_bound _ _ _ _ ha hp hq hn hd hv
  have h' := penalty_bound _ _ _ _ ha hp hq hn hd' hv'
  have b := bits_pos (q+l) (by omega)
  rcases (show l=0 ∨ l=1 ∨ 2 ≤ l by omega) with rfl|rfl|hl
  · simp only [Nat.add_zero] at b ⊢
    have := bits_step q
    omega
  · omega
  · omega

/-! ## Last congruences after clearing odd denominators -/

private theorem endpoint_unit (q z : Int) (hq : 4 ∣ q) (hz : z%2=1) :
    ∃ w, (q+1)*z^2=1+4*w := by
  obtain ⟨u,hu⟩ := hq
  have e : z = 2*(z/2)+1 := by omega
  exact ⟨u*z^2 + (z/2)^2 + z/2,by grind only⟩

/-- The two endpoint squares together supply exactly one more factor
of two, even after adding any multiple of four. -/
theorem two_endpoints (q x y u r : Int) (hq : 4 ∣ q)
    (hx : x%2=1) (hy : y%2=1) (hu : u%2=1) :
    Exact (u*((q+1)*x^2 + (2*q+1)*y^2) + 4*r) 1 := by
  obtain ⟨s,hs⟩ := endpoint_unit _ x hq hx
  obtain ⟨t,ht⟩ := endpoint_unit (2*q) y (Int.dvd_mul_of_dvd_right hq) hy
  have e : u = 2*(u/2)+1 := by omega
  exact ⟨u*(s+t)+u/2+r, by rw [hs,ht];grind only⟩

#print axioms fast_eq
#print axioms odd_reduction
#print axioms order9
#print axioms order17
#print axioms valuation5
#print axioms valuation9
#print axioms valuation17
#print axioms small_valuation
#print axioms small_nonzero
#print axioms dyadic_block
#print axioms odd_divisibility
#print axioms even_exponent_bound
#print axioms odd_exponent_bound
#print axioms dyadic_moment
#print axioms dyadic_parity
#print axioms dyadic_column_parity
#print axioms dyadic_two_even_columns
#print axioms kernel_expansion
#print axioms kernel_atom
#print axioms kernel_coefficient
#print axioms pair_divisibility
#print axioms rank_one_bound
#print axioms elementary_weighted
#print axioms elementary_gain
#print axioms separate_even_low
#print axioms separate_large
#print axioms separate_odd_interior
#print axioms two_endpoints

end Krawtchouk.Odd
