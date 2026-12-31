import Std

/-!
# OEIS A397445 at odd orders beyond 2^k + 1

Self-contained. The coefficient definition, labelled permanent, convolution,
dyadic block argument and reflected column decomposition below are adapted
from the earlier Krawtchouk developments (through Round 12). They are local
to this namespace so the file compiles with Std alone. The new parts are
a lower bound for every triple order, and a ternary coefficient extraction
which computes exact signed integers using only kernel reduction.
-/
namespace Krawtchouk.Odd.Triple

set_option maxHeartbeats 3000000

/-- Coefficient `[X^(r-1)] ∏_{a ∈ l} (1 + a X)`, padded with `0` at `r = 0`. -/
def coeff : List Int → Nat → Int
  | [], r => if r = 1 then 1 else 0
  | _ :: _, 0 => 0
  | a :: l, r + 1 => coeff l (r + 1) + a * coeff l r

def factors (N j : Nat) : List Int :=
  List.replicate j (-1 : Int) ++ List.replicate (N - j) (1 : Int)

def K (N i j : Nat) : Int :=
  coeff (factors N j) (i + 1)

/-! ### Equivalence with the Explicit Binomial Sum Formula -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n (k + 1) + binom n k

private theorem coeff_replicate_one (m i : Nat) :
    coeff (List.replicate m (1 : Int)) (i + 1) = (binom m i : Int) := by
  induction m generalizing i with
  | zero =>
    cases i with
    | zero => rfl
    | succ i => rfl
  | succ m ih =>
    rw [List.replicate_succ, coeff]
    cases i with
    | zero =>
      have h0 : coeff (List.replicate m (1 : Int)) 0 = 0 := by
        cases m <;> rfl
      rw [h0, ih 0]
      simp [binom]
    | succ i =>
      rw [ih (i + 1), ih i]
      simp [binom]

private theorem sum_range_succ_int (f : Nat → Int) (n : Nat) :
    ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

private theorem sum_map_add_int {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp [List.sum_cons, ih]
    omega

private theorem sum_map_mul_left_int {α : Type} (c : Int) (l : List α) (f : α → Int) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp [List.sum_cons, ih, Int.mul_add]

private theorem coeff_replicate_neg_one_append (j : Nat) (l : List Int) (i : Nat) :
    coeff (List.replicate j (-1 : Int) ++ l) (i + 1) =
      ((List.range (i + 1)).map
        (fun k => (-1 : Int) ^ k * (binom j k : Int) * coeff l (i - k + 1))).sum := by
  induction j generalizing i with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    cases i with
    | zero => simp [binom]
    | succ i =>
      have htail : ∀ k ∈ List.range (i + 1),
          (-1 : Int) ^ (k + 1) * (binom 0 (k + 1) : Int) * coeff l (i + 1 - (k + 1) + 1) = 0 := by
        intro k _
        simp [binom]
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      have hzero : ((List.range (i + 1)).map
          ((fun k => (-1 : Int) ^ k * (binom 0 k : Int) * coeff l (i + 1 - k + 1)) ∘ Nat.succ)).sum = 0 := by
        have : ∀ x ∈ (List.range (i + 1)).map
            ((fun k => (-1 : Int) ^ k * (binom 0 k : Int) * coeff l (i + 1 - k + 1)) ∘ Nat.succ), x = 0 := by
          intro x hx
          rw [List.mem_map] at hx
          rcases hx with ⟨k, hk, rfl⟩
          exact htail k hk
        clear htail
        generalize (List.range (i + 1)).map _ = xs at this ⊢
        induction xs with
        | nil => rfl
        | cons a t ihxs =>
          rw [List.sum_cons, this a (by simp), ihxs (fun y hy => this y (by simp [hy]))]
          simp
      rw [hzero]
      simp [binom]
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, coeff]
    cases i with
    | zero =>
      have h0 : coeff (List.replicate j (-1 : Int) ++ l) 0 = 0 := by
        cases h : (List.replicate j (-1 : Int) ++ l) <;> rfl
      rw [h0, ih 0]
      simp [binom]
    | succ i =>
      rw [ih (i + 1), ih i]
      have hLHS :
          ((List.range (i + 2)).map
              (fun k => (-1 : Int) ^ k * (binom j k : Int) * coeff l (i + 1 - k + 1))).sum =
          coeff l (i + 1 + 1) +
          ((List.range (i + 1)).map
              (fun k => (-1 : Int) ^ (k + 1) * (binom j (k + 1) : Int) * coeff l (i - k + 1))).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        simp only [binom, Nat.sub_zero, Int.pow_zero, Int.ofNat_one, Int.one_mul]
        congr 1
        congr 1
        apply List.map_congr_left
        intro k _
        simp only [Function.comp_apply]
        have hsub : i + 1 - (k + 1) + 1 = i - k + 1 := by omega
        rw [hsub]
      rw [hLHS]
      have hmul :
          (-1 : Int) * ((List.range (i + 1)).map
              (fun k => (-1 : Int) ^ k * (binom j k : Int) * coeff l (i - k + 1))).sum =
          ((List.range (i + 1)).map
              (fun k => (-1 : Int) ^ (k + 1) * (binom j k : Int) * coeff l (i - k + 1))).sum := by
        rw [← sum_map_mul_left_int]
        congr 1
        apply List.map_congr_left
        intro k _
        rw [Int.pow_succ]
        grind
      rw [hmul, Int.add_assoc, ← sum_map_add_int]
      have hRHS :
          ((List.range (i + 2)).map
              (fun k => (-1 : Int) ^ k * (binom (j + 1) k : Int) * coeff l (i + 1 - k + 1))).sum =
          coeff l (i + 1 + 1) +
          ((List.range (i + 1)).map
              (fun k => (-1 : Int) ^ (k + 1) * (binom (j + 1) (k + 1) : Int) * coeff l (i - k + 1))).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        simp only [binom, Nat.sub_zero, Int.pow_zero, Int.ofNat_one, Int.one_mul]
        congr 1
        congr 1
        apply List.map_congr_left
        intro k _
        simp only [Function.comp_apply]
        have hsub : i + 1 - (k + 1) + 1 = i - k + 1 := by omega
        rw [hsub]
        rfl
      rw [hRHS]
      congr 1
      congr 1
      apply List.map_congr_left
      intro k _
      simp only [binom]
      have hcast : ((binom j (k + 1) + binom j k : Nat) : Int) = (binom j (k + 1) : Int) + (binom j k : Int) := by
        omega
      rw [hcast]
      grind

def K_binom (N i j : Nat) : Int :=
  ((List.range (i + 1)).map
    (fun k => (-1 : Int) ^ k * (binom j k : Int) * (binom (N - j) (i - k) : Int))).sum

theorem K_eq_binomSum (N i j : Nat) : K N i j = K_binom N i j := by
  unfold K factors K_binom
  rw [coeff_replicate_neg_one_append]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [coeff_replicate_one]

/-! ### Matrix Permanent and Its Equivalence to Direct Sum Over Permutations -/

/-- Matrix permanent via cofactor expansion along columns `cols`, choosing distinct rows from `rows`. -/
def permOn (M : Nat → Nat → Int) : List Nat → List Nat → Int
  | _, [] => 1
  | rows, j :: js => (rows.map (fun i => M i j * permOn M (rows.erase i) js)).sum

/-- Permanent of an `n × n` matrix `M` indexed on `0, ..., n - 1`. -/
def perm (n : Nat) (M : Nat → Nat → Int) : Int :=
  permOn M (List.range n) (List.range n)

/-- All ordered selections of `k` distinct elements from `rows` (for `k = rows.length`, all permutations). -/
def bijections : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | rows, k + 1 =>
    rows.flatMap (fun i => (bijections (rows.erase i) k).map (fun p => i :: p))

def permDirect (n : Nat) (M : Nat → Nat → Int) : Int :=
  ((bijections (List.range n) n).map (fun σ => (List.zipWith M σ (List.range n)).prod)).sum

private theorem sum_flatMap_int {α β : Type} (l : List α) (f : α → List β) (g : β → Int) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem permOn_eq_bijections (M : Nat → Nat → Int) (rows cols : List Nat) :
    permOn M rows cols =
      ((bijections rows cols.length).map (fun σ => (List.zipWith M σ cols).prod)).sum := by
  induction cols generalizing rows with
  | nil => simp [permOn, bijections]
  | cons j js ih =>
    simp only [permOn, List.length_cons, bijections, sum_flatMap_int]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [List.map_map, ih (rows.erase i)]
    have hmap :
        (bijections (rows.erase i) js.length).map
            ((fun σ => (List.zipWith M σ (j :: js)).prod) ∘ (fun p => i :: p)) =
        (bijections (rows.erase i) js.length).map
            (fun p => M i j * (List.zipWith M p js).prod) := by
      apply List.map_congr_left
      intro p _
      simp [List.zipWith_cons_cons, List.prod_cons]
    rw [hmap, sum_map_mul_left_int]

theorem perm_eq_permDirect (n : Nat) (M : Nat → Nat → Int) :
    perm n M = permDirect n M := by
  unfold perm permDirect
  have h := permOn_eq_bijections M (List.range n) (List.range n)
  simpa using h

private theorem sum_perm_int {l₁ l₂ : List Int} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [List.sum_cons, ih]
  | swap a b t => simp [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem permOn_perm_rows (M : Nat → Nat → Int) (cols : List Nat) :
    ∀ {r₁ r₂ : List Nat}, r₁.Perm r₂ → permOn M r₁ cols = permOn M r₂ cols := by
  induction cols with
  | nil =>
    intro r₁ r₂ _
    rfl
  | cons j js ih =>
    intro r₁ r₂ hp
    simp only [permOn]
    have hmap :
        (r₁.map (fun i => M i j * permOn M (r₁.erase i) js)) =
        (r₁.map (fun i => M i j * permOn M (r₂.erase i) js)) := by
      apply List.map_congr_left
      intro i _
      rw [ih (hp.erase i)]
    rw [hmap]
    exact sum_perm_int (hp.map _)

private theorem range_map_sub_eq_reverse (N : Nat) :
    (List.range (N + 1)).map (fun i => N - i) = (List.range (N + 1)).reverse := by
  apply List.ext_getElem
  · simp
  · intro idx h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_range]
    omega

private theorem neg_one_pow_odd (k : Nat) (hk : k % 2 = 1) : (-1 : Int) ^ k = -1 := by
  have hk2 : k = 2 * (k / 2) + 1 := by omega
  rw [hk2, Int.pow_add, Int.pow_mul]
  have hsq : ((-1 : Int) ^ 2) = 1 := by decide
  rw [hsq]
  have h1 : (1 : Int) ^ (k / 2) = 1 := by
    induction (k / 2) with
    | zero => rfl
    | succ m ih => rw [Int.pow_succ, ih]; simp
  rw [h1]
  decide

/-! ## Square-free multiplication and dyadic moments -/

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
private theorem lin (f : Nat → Int) (F G : FunL) (a : Int) (l : List Nat) :
 D f (fun r => a*F r + G r) l = a*D f F l+D f G l := by
 induction l generalizing F G with
 | nil => simp [D]
 | cons x l ih =>
  simp only [D]
  rw [show pre x (fun r => a*F r+G r)=(fun r=>a*pre x F r+pre x G r) by rfl,ih]
  grind
private theorem commute (f g : Nat → Int) (F : FunL) (l : List Nat) :
 D f (D g F) l = D g (D f F) l := by
 induction l generalizing F with
 | nil => rfl
 | cons x l ih =>
  simp only [D]
  have e (b : Nat → Int) : pre x (D b F) = fun r => b x * F r + D b (pre x F) r := by
   funext r; rfl
  rw [e,e,lin,lin,ih]; grind
private theorem addD (f : Nat → Int) (F G : FunL) (l : List Nat) :
 D f (fun r => F r+G r) l = D f F l+D f G l := by simpa using lin f F G 1 l
private theorem plusComm (f g : Nat → Int) (F : FunL) :
 plus f (plus g F) = plus g (plus f F) := by
 funext l; unfold plus
 rw [addD f F (D g F),addD g F (D f F),commute]; grind

def spread (w f : Nat → Int) (F : FunL) : FunL
| [] => w 0 * F []
| x::l => f x * spread (fun i => w (i+1)) f F l + spread w f (pre x F) l

private theorem spLin (w f : Nat → Int) (F G : FunL) (a : Int) (l : List Nat) :
 spread w f (fun r => a*F r+G r) l = a*spread w f F l + spread w f G l := by
 induction l generalizing w F G with
 | nil => simp [spread]; grind
 | cons x l ih =>
  simp only [spread]; rw [ih]
  rw [show pre x (fun r => a*F r+G r)=(fun r => a*pre x F r+pre x G r) by rfl,ih]; grind

private theorem spComm (w f g : Nat → Int) (F : FunL) (l : List Nat) :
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

private theorem invAux (s : Nat) (f : Nat → Int) (F : FunL) (l : List Nat) :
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

private theorem inv (f : Nat → Int) (F : FunL) : spread sf f (plus f F)=F := by
 funext l
 induction l generalizing F with
 | nil => simp [spread,sf,plus,D]
 | cons x l ih =>
  rw [spread,show pre x (plus f F) = fun r => f x * F r + plus f (pre x F) r by
       funext r; simp [pre,plus,D]; grind,spLin,ih]
  have t := invAux 0 f F l
  simp only [Nat.zero_add] at t
  rw [t]; simp [pre]; grind
private theorem invComm (f g : Nat → Int) (F : FunL) :
 plus g (spread sf f F)=spread sf f (plus g F) := by
 funext l; unfold plus
 rw [spComm]
 simpa using (spLin sf f F (D g F) 1 l).symm

def col (M : Mat) (j : Nat) : Nat → Int := fun i => M i j
private theorem laplace (M : Mat) (c : List Nat) (x : Nat) (l : List Nat) :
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

private theorem dSum (f : Nat → Int) (F : FunL) (l : List Nat) (nd : l.Nodup) :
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

private theorem fullP (M : Mat) (c l : List Nat) (nd : l.Nodup) (ge : c.length ≤ l.length) :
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
private theorem sfPair (s : Nat) : ∃ z : Int, sf (2*s)=2^s*sf s*(2*z+1) := by
 induction s with
 | zero => exact ⟨0,rfl⟩
 | succ s ih =>
  obtain ⟨z,hz⟩ := ih
  refine ⟨-((s:Int)+1)*(2*z+1)+z,?_⟩
  rw [show 2*(s+1)=2*s+1+1 by omega,sf,sf,hz,sf,Int.pow_succ]
  grind

private theorem facAux (h s : Nat) (lt : s < 2^h) :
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

private theorem appendWt (M : Mat) (r l : List Nat) (x j : Nat) :
 wt M (r++x::l) j=wt M (x::r++l) j := by
 simp [wt]; grind

-- All proper blocks disappear modulo 2^len. The induction also covers
-- rectangular injections on fewer than 2^h distinct row labels.
private theorem leading (M : Mat) (c : List Nat) (h : Nat)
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

def S (f : Nat → Int) (n : Nat) := ((List.range n).map f).sum
private theorem stepS (f : Nat → Int) (n : Nat) : S f (n+1)=S f n + f n := by
 simp [S,List.range_succ]
private theorem shiftS (f : Nat → Int) (n m : Nat) :
 S f (n+m)=S f n+S (fun j=>f (n+j)) m := by
 induction m with
 | zero => simp [S]
 | succ m ih =>
  rw [←Nat.add_assoc,stepS,ih,stepS _ m]; omega
private theorem sumDiff (f g : Nat → Int) (n : Nat) (d : Int)
 (h : ∀ j<n, d ∣ f j-g j) : d ∣ S f n-S g n := by
 induction n with
 | zero => simp [S]
 | succ n ih =>
  obtain ⟨a,ha⟩ := ih (fun j hj => h j (by omega))
  obtain ⟨b,hb⟩ := h n (by omega)
  rw [stepS,stepS g]; exact ⟨a+b,by grind⟩

def Varies (f : Nat → Int) (b e : Nat) :=
 ∀ a j : Nat, j+2^a<b → (2:Int)^(a+e+1) ∣ f (j+2^a)-f j

private theorem sumBound (f : Nat → Int) (b e : Nat) (v : Varies f b e)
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

private theorem sumDiv (f : Nat → Int) (b : Nat) (v : Varies f b 0)
 (h : Nat) (hb : 2^h ≤ b) : (2:Int)^h ∣ S f (2^h) := by
 obtain ⟨a,ha⟩ := sumBound f b 0 v h hb
 exact ⟨a+f 0,by rw [Nat.add_zero] at ha; grind⟩

private theorem c0 (l : List Int) : coeff l 0=0 := by cases l <;> rfl
private theorem permC (l t : List Int) (e : l.Perm t) (i : Nat) : coeff l i=coeff t i := by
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

private theorem kStep (N i j : Nat) (hj : j≤N) :
 K (N+1) (i+1) (j+1)-K (N+1) (i+1) j= -2*K N i j := by
 have l : factors (N+1) (j+1)= -1::factors N j := by simp [factors,List.replicate_succ]
 have r : (factors (N+1) j).Perm (1::factors N j) := by
  unfold factors; rw [show N+1-j=N-j+1 by omega,List.replicate_succ]
  exact List.perm_middle
 unfold K; rw [l,permC _ _ r,coeff,coeff]; omega

-- A column displacement 2^a changes every coefficient by a multiple of 2^(a+1).
private theorem kVar (N i : Nat) : Varies (K N i) (N+1) 0 := by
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

private theorem varProd (f g : Nat → Int) (b e : Nat) (hf : Varies f b e) (hg : Varies g b e) :
 Varies (fun j=>f j*g j) b e := by
 intro a j hj
 obtain ⟨x,hx⟩ := hf a j hj
 obtain ⟨y,hy⟩ := hg a j hj
 exact ⟨x*g (j+2^a)+f j*y,by grind⟩

private theorem binPair (n i : Nat) :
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

private theorem negCoeff (l : List Int) (i : Nat) :
 coeff (l.map (fun x => -x)) (i+1)=(-1:Int)^i * coeff l (i+1) := by
 induction l generalizing i with
 | nil => cases i <;> simp [coeff]
 | cons x l ih =>
  rw [List.map_cons,coeff,coeff,ih]
  cases i with
  | zero => simp [c0]
  | succ i => rw [ih,Int.pow_succ]; grind

private theorem mirrorCol (N i j : Nat) (hj : j≤N) :
 K N i (N-j)=(-1:Int)^i * K N i j := by
 unfold K; rw [←negCoeff]
 apply permC
 simp [factors,Nat.sub_sub_self hj]
 exact List.perm_append_comm

private theorem extract (M : Mat) (c : List Nat) (j : Nat) (hj : j ∈ c) :
 P M c=plus (col M j) (P M (c.erase j)) := by
 induction c with
 | nil => contradiction
 | cons x c ih =>
  by_cases e : x=j
  · subst x; rw [List.erase_cons_head]; rfl
  rw [List.erase_cons_tail (by simpa using e),P,ih (by grind),P,plusComm]

private theorem transposed (M : Mat) (r c : List Nat) (nr : r.Nodup) (nc : c.Nodup)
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

private theorem scaleCol (M : Mat) (r c : List Nat) (a : Nat → Int) :
 permOn (fun i j => a j*M i j) r c=(c.map a).prod*permOn M r c := by
 induction c generalizing r with
 | nil => simp [permOn]
 | cons j c ih =>
  rw [permOn,permOn,List.map_cons,List.prod_cons,←sum_map_mul_left_int]
  congr 1; apply List.map_congr_left; intro i _
  rw [ih]; grind

private theorem congrP (M B : Mat) (r c : List Nat) (e : ∀ i ∈ r, ∀ j ∈ c,M i j=B i j) :
 permOn M r c=permOn B r c := by
 induction c generalizing r with
 | nil => rfl
 | cons j c ih =>
  rw [permOn,permOn]
  congr 1; apply List.map_congr_left; intro i hi
  rw [e i hi j (by simp),ih _ (fun x hx y hy => e x (List.mem_of_mem_erase hx) y (by simp [hy]))]

def cv (f g : FunL) : FunL
| [] => f [] * g []
| i::l => cv (pre i f) g l + cv f (pre i g) l
def add (f g : FunL) : FunL := fun l=>f l+g l
def sm (a : Int) (f : FunL) : FunL := fun l=>a*f l
local infixl:70 " ⊛ " => cv
private theorem comm (f g : FunL) : f ⊛ g=g ⊛ f := by
 funext l;induction l generalizing f g with
 | nil => simp [cv,Int.mul_comm]
 | cons i l ih => rw [cv,cv.eq_2 g f,ih (pre i f),ih f,Int.add_comm]
private theorem addL (f g u : FunL) : add f g ⊛ u=add (f ⊛ u) (g ⊛ u) := by
 funext l;induction l generalizing f g u with
 | nil => simp [cv,add,Int.add_mul]
 | cons i l ih =>
   rw [cv,show pre i (add f g)=add (pre i f) (pre i g) by rfl,ih,ih]
   change _=(f ⊛ u) (i::l)+(g ⊛ u) (i::l)
   rw [cv.eq_2 f u,cv.eq_2 g u]; unfold add;omega
private theorem smL (a : Int) (f g : FunL) : sm a f ⊛ g=sm a (f ⊛ g) := by
 funext l;induction l generalizing f g with
 | nil => simp [cv,sm,Int.mul_assoc]
 | cons i l ih =>
  rw [cv,show pre i (sm a f)=sm a (pre i f) by rfl,ih,ih]
  change _=a*(f ⊛ g) (i::l)
  rw [cv.eq_2 f g,Int.mul_add];rfl
private theorem smR (a : Int) (f g : FunL) : f ⊛ sm a g=sm a (f ⊛ g) := by rw [comm,smL,comm g f]
private theorem addR (f g u : FunL) : f ⊛ add g u=add (f ⊛ g) (f ⊛ u) := by rw [comm,addL,comm g f,comm u f]
private theorem preCV (i : Nat) (f g : FunL) :
 pre i (f ⊛ g)=add (pre i f ⊛ g) (f ⊛ pre i g) := by funext; rfl
private theorem assoc (f g u : FunL) : (f ⊛ g) ⊛ u=f ⊛ (g ⊛ u) := by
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
private theorem unit (f : FunL) : E 0 ⊛ f=f := by
 have zz (g : FunL) (l : List Nat) : ((fun _=>0) ⊛ g) l=0 := by
  induction l generalizing g with
  | nil => simp [cv]
  | cons i l ih =>
    rw [cv,show pre i (fun _=>0)=(fun _=>0) by rfl,ih,ih];rfl
 funext l;induction l generalizing f with
 | nil => simp [cv,E]
 | cons i l ih =>
  rw [cv,show pre i (E 0)=(fun _=>0) by funext; simp [pre,E],zz,ih,Int.zero_add];rfl

private theorem linear (f : Nat → Int) (g : FunL) : L f ⊛ g=D f g := by
 funext l;induction l generalizing g with
 | nil => simp [D,cv,L]
 | cons i l ih =>
  have t : pre i (L f)=sm (f i) (E 0) := by
   funext r; cases r <;> simp [pre,L,sm,E]
  rw [cv,t,smL,unit,ih,D];rfl

def J (M : Mat) : List Nat → FunL
| [] => E 0
| j::c => D (col M j) (J M c)
private theorem concat (M : Mat) (u v : List Nat) : J M (u++v)=J M u ⊛ J M v := by
 induction u with
 | nil => simp [J,unit]
 | cons j u ih =>
  rw [List.cons_append,J,J.eq_2 M j u,←linear,←linear,assoc,ih]

private theorem dep (f : Nat → Int) (g v : FunL) (l : List Nat)
 (h : ∀ r : List Nat, r.length+1=l.length → g r=v r) : D f g l=D f v l := by
 induction l generalizing g v with
 | nil => rfl
 | cons i l ih =>
   rw [D,D.eq_2 f v,h l rfl,ih (pre i g) (pre i v)]
   intro r hr;exact h (i::r) (by simp at *;omega)
private theorem depZero (f : Nat → Int) (g : FunL) (l : List Nat)
 (h : ∀ r : List Nat, r.length+1=l.length → g r=0) : D f g l=0 := by
 induction l generalizing g with
 | nil => rfl
 | cons i l ih =>
   rw [D,h l rfl,ih (pre i g) (by intro r hr; exact h (i::r) (by simp at *;omega))];simp

private theorem degree (M : Mat) (u l : List Nat) (ne : l.length≠u.length) : J M u l=0 := by
 induction u generalizing l with
 | nil => cases l <;> simp_all [J,E]
 | cons j u ih =>
  rw [J];apply depZero;intro r hr;apply ih; simp at ne;omega
private theorem over (M : Mat) (u l : List Nat) (lt : u.length<l.length) : P M u l=0 := by
 induction u generalizing l with
 | nil => cases l <;> simp_all [P]
 | cons j u ih =>
  rw [P,plus,ih l (by simp at lt;omega),Int.zero_add];apply depZero;intro r hr;apply ih;simp at lt;omega
private theorem same (M : Mat) (u l : List Nat) (eq : u.length=l.length) : J M u l=P M u l := by
 induction u generalizing l with
 | nil => cases l <;> simp_all [P,E,J]
 | cons j u ih =>
  rw [J,P,plus,over M u l (by simp at eq;omega),Int.zero_add]
  apply dep;intro r hr;apply ih;simp at eq;omega
private theorem permJ (M : Mat) (u l : List Nat) (nd : l.Nodup) (eq : u.length=l.length) :
 J M u l=permOn M l u := by rw [same _ _ _ eq,fullP _ _ _ nd (by omega),ite_eq_left eq]

section
def Slope (f g : Nat → Int) (n : Nat) :=
 Varies g (n-1) 0 ∧ ∀ j, j+1<n → f (j+1)-f j=2*g j

variable {f g : Nat → Int} {n : Nat}
private theorem tel (v : Slope f g n) (j u : Nat) (h : j+u<n) :
 f (j+u)-f j=2*S (fun x=>g (j+x)) u := by
 induction u with
 | zero => simp [S]
 | succ u ih =>
  have := v.2 (j+u) (by omega)
  rw [stepS,←Nat.add_assoc];specialize ih (by omega);omega

private theorem slide (v : Slope f g n) {j u} (h : j+u<n) :
 Varies (fun x=>g (j+x)) u 0 := by
 intro a t l;dsimp;rw [←Nat.add_assoc]; exact v.1 a (j+t) (by omega)

private theorem varied (v : Slope f g n) : Varies f n 0 := by
 intro a j l
 obtain ⟨t,e⟩ := sumDiv _ _ (slide v l) a (by omega)
 rw [tel v _ _ l,e,Nat.add_zero,Int.pow_succ]
 exact ⟨t,by ac_rfl⟩

private theorem evenV (v : Varies f n 0) {a} (l : 2*2^a≤n+1) :
 Varies (fun i=>f (2*i)) (2^a) 1 := by
 intro t j hj; dsimp
 rw [Nat.mul_add,Nat.mul_comm 2 (2^t),←Nat.pow_succ]
 exact v (t+1) (2*j) (by rw [Nat.pow_succ];omega)

private theorem pairSum (v : Slope f g n) (u : Nat) (l : 2*u≤n) :
 S f (2*u)=2*(S (fun j=>f (2*j)) u + S (fun j=>g (2*j)) u) := by
 induction u with
 | zero => simp [S]
 | succ u ih =>
  have := v.2 (2*u) (by omega)
  rw [show 2*(u+1)=2*u+1+1 by omega,stepS,stepS,ih (by omega),stepS _ u, stepS _ u];omega

private theorem momentSlope (v : Slope f g n) (h : Nat) (pos : 1≤h) (l : 2^h≤n) :
 ∃ z : Int, S f (2^h)=2^h*(f 0+g 0+2*z) := by
 cases h with
 | zero => omega
 | succ a =>
  rw [Nat.pow_succ'] at l ⊢
  obtain ⟨x,hx⟩ := sumBound _ _ _ (evenV (varied v) (a:=a) (by omega)) a (by omega)
  obtain ⟨y,hy⟩ := sumBound _ _ _ (evenV v.1 (a:=a) (by omega)) a (by omega)
  rw [Int.pow_succ] at hx hy ⊢
  simp only [Nat.mul_zero] at hx hy
  rw [pairSum v _ l,Int.sub_eq_iff_eq_add.mp hx,Int.sub_eq_iff_eq_add.mp hy]
  exact ⟨x+y,by grind⟩

private theorem parity (v : Varies f n 0) (j : Nat) (l : j<n) : f j%2=f 0%2 := by
 induction j with
 | zero => rfl
 | succ j ih =>
  have t : (2:Int) ∣ f (j+1)-f j := v 0 j (by simpa using l)
  specialize ih (by omega);omega

private theorem slopeShift (v : Slope f g n) (j u : Nat) (l : j+u≤n) :
 Slope (fun i => f (j+i)) (fun i => g (j+i)) u := by
 constructor
 · intro a t ha;have := Nat.pow_pos (a:=2) (n:=a) (by decide);dsimp;rw [←Nat.add_assoc];exact v.1 a (j+t) (by omega)
 · intro t ht;dsimp;rw [←Nat.add_assoc];exact v.2 _ (by omega)

private theorem sumEven (v : Slope f g n) (e : f 0%2=0) (d : g 0%2=0)
 (a j : Nat) (l : j+2^a≤n) : (2:Int)^(a+1) ∣ S (fun i=>f (j+i)) (2^a) := by
 have pv := Nat.pow_pos (a:=2) (n:=a) (by decide)
 have ev := parity (varied v) j (by omega)
 by_cases z : a=0
 · subst a; simp [S,List.range_succ];omega
 have p : 2≤2^a := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) (by omega)
 have od := parity v.1 j (by omega)
 obtain ⟨x,hx⟩ := momentSlope (slopeShift v j _ l) a (by omega) (by omega)
 rw [Nat.add_zero] at hx
 rw [hx,Int.pow_succ]
 have : (2:Int) ∣ (f j+g j+2*x) := by omega
 exact Int.mul_dvd_mul_left _ this

private theorem kslope (N i : Nat) : Slope (K (N+1) (i+1)) (fun j=> -K N i j) (N+2) := by
 constructor
 · intro a j l
   obtain ⟨t,ht⟩ := kVar N i a j (by omega)
   exact ⟨-t,by dsimp;rw [Int.mul_neg,←ht];omega⟩
 · intro j l;dsimp;rw [kStep _ _ _ (by omega)];omega

private theorem zeroK (N i : Nat) : K N i 0=binom N i := by simp [K,factors,coeff_replicate_one]

private theorem highK (N i : Nat)
 (e : binom (N+1) (i+1)%2=0) (d : binom N i%2=0) :
 Varies (K (N+2) (i+2)) (N+3) 1 := by
 intro a j l
 have vv := kslope N i
 obtain ⟨x,hx⟩ := sumEven vv (by rw [zeroK];omega) (by rw [zeroK];omega) a j (by omega)
 have t := tel (kslope (N+1) (i+1)) j (2^a) (by omega : j+2^a<N+3)
 have u (m : Nat) : S (fun w=> -K (N+1) (i+1) (j+w)) m= -S (fun w=>K (N+1) (i+1) (j+w)) m := by
  induction m with
  | zero => simp [S]
  | succ m ih => rw [stepS,stepS,ih];omega
 rw [t,u,hx,Int.pow_succ]
 exact ⟨-x,by grind⟩

end

/-! ## Reflected pairs and the central column -/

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

private theorem lowerPower {a b : Nat} {z : Int} (le : a ≤ b) (d : (2:Int)^b ∣ z) :
    (2:Int)^a ∣ z := by
  apply Int.dvd_trans _ d
  rw [show b=a+(b-a) by omega, Int.pow_add]
  exact Int.dvd_mul_right _ _

/-- A square block whose rows vary by multiples of 2^(a+1) across each
step of length 2^a has a factor 2^(size-1), also with repeated row labels. -/
private theorem dyadic_block (B : Mat) (h : Nat) (hv : ∀ i, Varies (B i) (2^h) 0)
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

/-! ## An all-exponents lower bound for the triple family

Strip the extra factor on the interior of the middle third. The normalized
rows still have order-zero variation. Split the column interval into two
dyadic intervals and a singleton, using the same cutoff on both intervals. -/

namespace Bound

private def divider (k i : Nat) : Nat := if 2^k < i ∧ i < 2*2^k then 2 else 1

private def trim (k : Nat) : Mat :=
  fun i j => K (3*2^k) i j / (divider k i : Int)

private theorem pascal_step (n i : Nat) :
    binom n (i+1)*(i+1) + binom n i*i = n*binom n i := by
  induction n generalizing i with
  | zero => cases i <;> simp [binom]
  | succ n ih =>
    cases i with
    | zero =>
      have t := ih 0
      simp [binom] at t ⊢
      exact t
    | succ i =>
      have x := ih i
      have y := ih (i+1)
      rw [binom,binom]
      grind only

private theorem bin_step (N i : Nat) (hi : i≤N) (hp : i≠0) :
    N*binom (N-1) (i-1)=binom N i*i := by
  cases i with
  | zero => omega
  | succ i =>
    cases N with
    | zero => omega
    | succ n =>
      rw [Nat.add_sub_cancel,Nat.add_sub_cancel,binom]
      have := pascal_step n i
      grind only

private theorem bin_above (n i : Nat) (hi : n<i) : binom n i=0 := by
  induction n generalizing i with
  | zero => cases i with
    | zero => omega
    | succ i => rfl
  | succ n ih => cases i with
    | zero => omega
    | succ i => rw [binom,ih _ (by omega),ih _ (by omega)]

private theorem middle_bin (k j : Nat) (hj : 2^k ≤ j ∧ j < 2*2^k) :
    binom (3*2^k-1) j % 2 = 0 := by
  induction k generalizing j with
  | zero =>
    rw [Nat.pow_zero] at hj
    rw [show j=1 by omega]
    decide
  | succ k ih =>
    rw [Nat.pow_succ] at hj ⊢
    have h := ih (j/2) (by omega)
    have v := binPair (3*2^k-1) (j/2)
    rw [show 3*(2^k*2)-1 = 2*(3*2^k-1)+1 by omega]
    rcases (show j=2*(j/2) ∨ j=2*(j/2)+1 by omega) with e|e <;> rw [e] <;> omega

private theorem middle_info (k i : Nat) (hm : 2^k < i ∧ i < 2*2^k) :
    binom (3*2^k) i % 2 = 0 ∧ binom (3*2^k-1) (i-1) % 2 = 0 ∧
    Varies (K (3*2^k) i) (3*2^k+1) 1 := by
  have e := middle_bin k (i-1) (by omega)
  have e' := middle_bin k i (by omega)
  have o : (3*2^k-1)%2=1 := by
    cases k with
    | zero => rw [Nat.pow_zero] at hm; omega
    | succ k => rw [Nat.pow_succ]; omega
  have p := bin_step (3*2^k-1) (i-1) (by omega) (by omega)
  obtain ⟨n,hn⟩ : ∃ n, 3*2^k=n+2 := ⟨3*2^k-2,by omega⟩
  obtain ⟨t,ht⟩ : ∃ t, i=t+2 := ⟨i-2,by omega⟩
  refine ⟨?_,e,?_⟩
  · rw [hn,ht] at e e' ⊢
    change binom (n+1) (t+1)%2=0 at e
    change binom (n+1) (t+1+1)%2=0 at e'
    rw [binom]
    omega
  · have d := congrArg (·%2) p
    rw [Nat.mul_mod,Nat.mul_mod (binom _ _),o,e] at d
    rw [hn,ht] at d e ⊢
    apply highK _ _ e
    simpa using d

private theorem restore (k i j : Nat) (hj : j < 3*2^k+1) :
    (divider k i : Int) * trim k i j = K (3*2^k) i j := by
  unfold trim divider
  split
  · rename_i hm
    have z := (middle_info k i hm).1
    have p := parity (kVar (3*2^k) i) j hj
    rw [zeroK] at p
    omega
  · simp

private theorem trim_var (k i : Nat) :
    Varies (trim k i) (3*2^k+1) 0 := by
  by_cases hm : 2^k < i ∧ i < 2*2^k
  · intro a j hj
    obtain ⟨z,hz⟩ := (middle_info k i hm).2.2 a j hj
    have p := restore k i (j+2^a) hj
    have q := restore k i j (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hj)
    rw [show divider k i = 2 by simp [divider, hm]] at p q
    rw [Int.pow_succ,Int.mul_right_comm] at hz
    exact ⟨z,by rw [Nat.add_zero]; omega⟩
  · have e : trim k i = K (3*2^k) i := by funext j; simp [trim,divider,hm]
    rw [e]
    exact kVar _ _

private theorem trim_dvd (k i : Nat) :
    2^k ∣ binom (3*2^k) i / divider k i * i := by
  by_cases hi : i ≤ 3*2^k
  · by_cases hz : i=0
    · rw [hz,Nat.mul_zero]; exact Nat.dvd_zero _
    have h := bin_step (3*2^k) i hi hz
    unfold divider
    split
    · rename_i hm
      obtain ⟨d,e,_⟩ := middle_info k i hm
      have u : 2*(binom (3*2^k) i / 2) = binom (3*2^k) i := by omega
      have v : 2*(binom (3*2^k-1) (i-1) / 2) = binom (3*2^k-1) (i-1) := by omega
      refine ⟨3 * (binom (3*2^k-1) (i-1) / 2),Nat.eq_of_mul_eq_mul_left (show 0<2 by decide) ?_⟩
      rw [← Nat.mul_assoc,u,←h]
      conv => lhs; rw [←v]
      ac_rfl
    · rw [Nat.div_one,←h]
      exact ⟨3*binom (3*2^k-1) (i-1),by ac_rfl⟩
  · rw [bin_above _ _ (by omega),Nat.zero_div,Nat.zero_mul]
    exact Nat.dvd_zero _

/-! Local forms of the dyadic grouping lemmas from Round 11. -/
private def hasPower (e : Nat) (f : FunL) : Prop := ∀ l, (2 : Int)^e ∣ f l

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
    (2 : Int)^p ∣ rowWeight k p i * trim k i 0 := by
  induction p with
  | zero => simp
  | succ p ih =>
    by_cases h : 2^(k-p) ∣ i
    · rw [rowWeight, ite_eq_left h, Int.mul_assoc, Int.pow_succ']
      exact Int.mul_dvd_mul_left _ (ih (by omega))
    · apply Int.dvd_mul_of_dvd_right
      have v := row_strip (trim_dvd k i) (by omega : p ≤ k) h
      unfold trim
      rw [zeroK]
      simpa only [Int.natCast_ediv, Int.natCast_pow, show ((2:Nat):Int) = 2 by rfl] using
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
    ((List.range (3*2^k+1)).map (rowWeight k p)).prod = (2:Int)^(3*2^p+p-3) := by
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
    have hdiv : 3*2^k/2^(k-p) = 3*2^p := by
      have eq : 2^k = 2^p*2^(k-p) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      rw [eq,← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
    have pos : 0 < 2^p := Nat.pow_pos (by decide)
    rw [he, row_prod_split, row_threshold, hdiv, ih (by omega), ← Int.pow_add,
      show 3*2^p+1+(3*2^p+p-3) = 3*2^(p+1)+(p+1)-3 by rw [Nat.pow_succ]; omega]

private theorem weighted_perm (M : Mat) (a : Nat → Int) (n : Nat) :
    perm n (fun i j => a i * M i j) = ((List.range n).map a).prod * perm n M := by
  unfold perm
  rw [transposed _ _ _ List.nodup_range List.nodup_range rfl,
      transposed M _ _ List.nodup_range List.nodup_range rfl]
  exact scaleCol (fun i j => M j i) _ _ _

private theorem divider_prod (k : Nat) :
    ((List.range (3*2^k+1)).map (fun i => (divider k i : Int))).prod = (2:Int)^(2^k-1) := by
  have aux (n : Nat) :
      ((List.range n).map (fun i => (divider k i : Int))).prod =
        (2:Int)^(min n (2*2^k) - (2^k+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.prod_append,ih]
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Int.mul_one]
      by_cases h : 2^k < n ∧ n < 2*2^k
      · rw [show divider k n = 2 by simp [divider,h],
          show min (n+1) (2*2^k) - (2^k+1) = min n (2*2^k) - (2^k+1) + 1 by omega,
          Int.pow_succ]
        rfl
      · rw [show divider k n = 1 by simp [divider,h],
          show min (n+1) (2*2^k) - (2^k+1) = min n (2*2^k) - (2^k+1) by omega]
        simp
  rw [aux,show min (3*2^k+1) (2*2^k) - (2^k+1) = 2^k-1 by omega]

private theorem restore_perm (k : Nat) :
    perm (3*2^k+1) (K (3*2^k)) = (2:Int)^(2^k-1)*perm (3*2^k+1) (trim k) := by
  rw [←divider_prod,←weighted_perm]
  apply congrP
  intro i _ j hj
  exact (restore k i j (List.mem_range.mp hj)).symm

private theorem translateJ (M : Mat) (b : Nat) (c : List Nat) :
    J M (c.map (fun j => b+j)) = J (fun i j => M i (b+j)) c := by
  induction c with
  | nil => rfl
  | cons j c ih =>
    rw [List.map_cons,J,ih,J]
    rfl

private theorem triple_columns (M : Mat) (k p : Nat) (hp : p ≤ k)
    (hv : ∀ i, Varies (M i) (3*2^k+1) 0)
    (hz : ∀ i, (2:Int)^p ∣ M i 0) :
    ∃ e : Nat, e + 6*2^(k-p) + (p+2) = 9*2^k ∧
      (2:Int)^e ∣ perm (3*2^k+1) M := by
  have len : 3*2^k = 2^(k+1)+2^k := by rw [Nat.pow_succ]; omega
  have init (i : Nat) : (2:Int)^p ∣ M i (2^(k+1)) := by
    have v := hv i (k+1) 0 (by omega)
    rw [Nat.zero_add] at v
    simpa only [Int.sub_add_cancel] using Int.dvd_add (lowerPower (by omega) v) (hz i)
  have last (i : Nat) : (2:Int)^p ∣ M i (3*2^k) := by
    have v := hv i k (2^(k+1)) (by omega)
    rw [←len] at v
    simpa only [Int.sub_add_cancel] using Int.dvd_add (lowerPower (by omega) v) (init i)
  have v₁ (i : Nat) : Varies (M i) (2^(k+1)+1) 0 := by
    intro a j hj
    exact hv i a j (by omega)
  have v₂ (i : Nat) : Varies (fun j => M i (2^(k+1)+j)) (2^k+1) 0 := by
    intro a j hj
    dsimp
    rw [←Nat.add_assoc]
    exact hv i a (2^(k+1)+j) (by omega)
  obtain ⟨e,he,h₁⟩ := tails M (k+1) p (by omega) v₁ hz (k+1) 0 (by omega) (by omega)
  obtain ⟨f,hf,h₂⟩ := tails (fun i j => M i (2^(k+1)+j)) k p hp v₂ init k 0 (by omega) (by omega)
  simp [multiples] at h₁ h₂
  rw [←translateJ] at h₂
  have h₃ : hasPower p (J M [3*2^k]) := by
    have t := progression M 0 p (3*2^k) _ hv last (by simp)
    simpa only [Nat.pow_zero,List.range_succ,List.range_zero,List.nil_append,
      List.map_cons,List.map_nil,Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.sub_self] using t
  have h := combine (combine h₁ h₂) h₃
  rw [←List.range_add,←len,←List.range_succ] at h
  refine ⟨e+f+p,?_,?_⟩
  · rw [show k+1-p=k-p+1 by omega,Nat.pow_succ,Nat.pow_succ 2 k] at he
    omega
  · unfold perm
    rw [← permJ _ _ _ List.nodup_range rfl]
    exact h _

end Bound

open Bound

/-- Every cutoff p from zero through k gives a divisibility certificate.
The best of these bounds is obtained at p = ⌈k/2⌉. -/
theorem triple_divisibility (k p : Nat) (hp : p ≤ k) :
    (2:Int)^(10*2^k - 6*2^(k-p) - 3*2^p - 2*p) ∣ perm (3*2^k+1) (K (3*2^k)) := by
  let M : Mat := fun i j => rowWeight k p i * trim k i j
  have hv (i : Nat) : Varies (M i) (3*2^k+1) 0 := by
    apply varProd _ _ _ _ _ (trim_var k i)
    intro a j _
    simp
  have hz (i : Nat) : (2:Int)^p ∣ M i 0 := rowWeight_dvd k p i hp
  obtain ⟨e,he,h⟩ := triple_columns M k p hp hv hz
  unfold M at h
  rw [weighted_perm,rowWeight_prod k p hp] at h
  have t := Int.mul_dvd_mul_left ((2:Int)^(2^k-1)) h
  rw [←Int.pow_add,Int.mul_left_comm,← restore_perm k] at t
  have p₁ : 0 < 2^p := Nat.pow_pos (by decide)
  have k₁ : 0 < 2^k := Nat.pow_pos (by decide)
  by_cases h : 3*2^p+p-3 ≤ 2^k-1+e
  · apply Int.dvd_of_mul_dvd_mul_left
      (show (2:Int)^(3*2^p+p-3) ≠ 0 from Int.pow_ne_zero (by decide))
    rw [← Int.pow_add]
    exact lowerPower (by omega) t
  · rw [show 10*2^k - 6*2^(k-p) - 3*2^p - 2*p = 0 by omega]
    simp

theorem triple_even_bound (a : Nat) :
    (2:Int)^(10*2^(2*a) - 9*2^a - 2*a) ∣ perm (3*2^(2*a)+1) (K (3*2^(2*a))) := by
  have h := triple_divisibility (2*a) a (by omega)
  rw [show 2*a-a=a by omega] at h
  exact lowerPower (by omega) h

theorem triple_odd_bound (a : Nat) :
    (2:Int)^(10*2^(2*a+1) - 12*2^a - (2*a+2)) ∣
      perm (3*2^(2*a+1)+1) (K (3*2^(2*a+1))) := by
  have h := triple_divisibility (2*a+1) (a+1) (by omega)
  rw [show 2*a+1-(a+1)=a by omega,Nat.pow_succ 2 a] at h
  exact lowerPower (by omega) h

/-! ## Coefficient extraction with ternary weights

For m paired columns assign exponents 1,3,...,3^(m-1), and use
exponent zero for the optional singleton. Among terms of degree at
most 2m+1, only multiplicities (2,...,2) achieve 3^m-1. Each carry
costs two extra choices. Code records an expansion as a sum of
monomials without materializing its coefficient list. The third
coordinate bounds the sum of absolute coefficients. -/

private def mag (w : Int) : Int := w.natAbs

private inductive Code (b : Int) (m n : Nat) : Int → Int → Int → Prop
| mono (w : Int) (e : Nat) (budget : ∀ z : Nat, e+z+1=3^m → 2*m ≤ n+z) :
    Code b m n (w*b^e) (if n ≤ 2*m+1 ∧ e+1=3^m then 2^m*w else 0) (mag w)
| plus {x y v t C D : Int} : Code b m n x v C → Code b m n y t D →
    Code b m n (x+y) (v+t) (C+D)

private theorem mag_mul (x y : Int) : mag (x*y) = mag x * mag y := by
  simp [mag,Int.natAbs_mul]

private theorem Code.lift {b x v C : Int} {m n : Nat} (h : Code (b^3) m n x v C)
    (a : Nat) (w : Int) :
    Code b (m+1) (a+n) (w*b^a*x) ((if a=2 then 2*w else 0)*v) (mag w * C) := by
  induction h with
  | plus h k ih ik =>
    rw [Int.mul_add,Int.mul_add,Int.mul_add]
    exact .plus ih ik
  | mono u e hb =>
    have bd (z : Nat) (hz : a+3*e+z+1=3^(m+1)) : 2*(m+1) ≤ a+n+z := by
      rw [Nat.pow_succ] at hz
      have := hb (3^m-e-1) (by omega)
      omega
    have keep : (a+n ≤ 2*(m+1)+1 ∧ a+3*e+1=3^(m+1)) ↔
        a=2 ∧ n ≤ 2*m+1 ∧ e+1=3^m := by
      rw [Nat.pow_succ]
      constructor
      · intro ⟨ha,he⟩
        have := hb (3^m-e-1) (by omega)
        omega
      · omega
    have t := Code.mono (b:=b) (n:=a+n) (m:=m+1) (w*u) _ bd
    simp only [keep] at t
    rw [mag_mul,Int.pow_add,Int.pow_mul,Int.pow_succ (2:Int)] at t
    rw [show w*b^a*(u*(b^3)^e)=w*u*(b^a*(b^3)^e) by ac_rfl]
    have e : ((if a=2 then 2*w else 0)*(if n ≤ 2*m+1 ∧ e+1=3^m then 2^m*u else 0)) =
        (if a=2 ∧ n ≤ 2*m+1 ∧ e+1=3^m then (2:Int)^m*2*(w*u) else 0) := by
      split <;> split <;> split <;> grind only
    rw [e]; exact t

private def rp (f : Nat → Int) : FunL := fun r => (r.map f).prod

private theorem rp_concat (f g : Nat → Int) (r : List Nat) :
    rp (fun i => f i + g i) r = cv (rp f) (rp g) r := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    have e (f : Nat → Int) : pre i (rp f) = sm (f i) (rp f) := by
      funext; rfl
    rw [cv,e,e,smL,smR]
    change (f i + g i) * rp _ r = f i * cv _ _ r + g i * cv _ _ r
    rw [ih,Int.add_mul]

private def dup : List Nat → List Nat
| [] => []
| j::c => j::j::dup c

private def line (M : Mat) (s : Nat → Int) : List Nat → Int → Nat → Int
| [], _, i => s i
| j::c, b, i => M i j*b + line M s c (b^3) i

private def norm (M : Mat) (s : Nat → Int) : List Nat → Nat → Int
| [], i => mag (s i)
| j::c, i => mag (M i j) + norm M s c i

private def withCenter (M : Mat) (t : Nat) (c : List Nat) :=
  add (J M (dup c)) (J M (dup c ++ [t]))

private theorem rp_mag (f : Nat → Int) (r : List Nat) :
    rp (fun i => mag (f i)) r = mag (rp f r) := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    simp only [rp,List.map_cons,List.prod_cons,mag_mul] at ih ⊢
    rw [ih]

private theorem rp_scale (f : Nat → Int) (b : Int) (r : List Nat) :
    rp (fun i => f i*b) r = rp f r*b^r.length := by
  induction r with
  | nil => simp [rp]
  | cons i r ih =>
    simp only [rp,List.map_cons,List.prod_cons,List.length_cons,Int.pow_succ] at ih ⊢
    rw [ih]; ac_rfl

private theorem both (M : Mat) (j : Nat) (r : List Nat) :
    J M [j,j] r = if r.length=2 then 2*rp (col M j) r else 0 := by
  by_cases e : r.length = 2
  · match r with
    | [a,b] =>
      simp [J,D,E,pre,col,rp]
      grind only
    | [] | [_] | _::_::_::_ => simp at e
  · rw [degree _ _ _ (by simp;omega),ite_eq_right e]

private theorem cv_code {m : Nat} {b : Int} (r : List Nat) (d : Nat)
    (f g u v w z : FunL)
    (h : ∀ l k : List Nat, Code b m (l.length+k.length+d)
      (f l * g k) (u l * v k) (w l * z k)) :
    Code b m (r.length+d) (cv f g r) (cv u v r) (cv w z r) := by
  induction r generalizing d f g u v w z with
  | nil => exact h [] []
  | cons i r ih =>
    simp only [cv,List.length_cons,show r.length+1+d=r.length+(d+1) by omega]
    apply Code.plus
    · apply ih; intro l k
      simpa only [pre,List.length_cons,show l.length+1+k.length+d=l.length+k.length+(d+1) by omega]
        using h (i::l) k
    · apply ih; intro l k
      simpa only [pre,List.length_cons,show l.length+(k.length+1)+d=l.length+k.length+(d+1) by omega]
        using h l (i::k)

private theorem pack (M : Mat) (t : Nat) (c r : List Nat) (b : Int) :
    Code b c.length r.length (rp (line M (col M t) c b) r)
      (withCenter M t c r) (rp (norm M (col M t) c) r) := by
  induction c generalizing r b with
  | nil =>
    have t0 := Code.mono (b:=b) (m:=0) (n:=r.length) (rp (col M t) r) 0 (by intros;omega)
    simp only [Int.pow_zero,Int.mul_one,Int.one_mul,Nat.pow_zero,Nat.mul_zero,
      Nat.zero_add,and_true] at t0
    change Code b 0 r.length (rp (col M t) r) _ (rp (fun i => mag (col M t i)) r)
    rw [rp_mag]
    have e : withCenter M t [] r = if r.length ≤ 1 then rp (col M t) r else 0 := by
      match r with
      | [] => rfl
      | [_] => simp [withCenter,dup,add,J,D,E,rp]
      | _::_::_ =>
        unfold withCenter add
        rw [degree _ _ _ (by simp [dup]),degree _ _ _ (by simp [dup])]
        simp
    rw [e]; exact t0
  | cons j c ih =>
    have cen : withCenter M t (j::c) = cv (J M [j,j]) (withCenter M t c) := by
      unfold withCenter
      change add (J M ([j,j]++dup c)) (J M ([j,j]++(dup c ++ [t]))) = _
      rw [concat,concat,addR]
    change Code b (c.length+1) r.length
      (rp (fun i => col M j i * b + line M (col M t) c (b^3) i) r) _
      (rp (fun i => mag (col M j i) + norm M (col M t) c i) r)
    rw [rp_concat,rp_concat,cen]
    apply cv_code (d:=0)
    intro l k
    rw [rp_scale,rp_mag,both]
    exact (ih k (b^3)).lift l.length (rp (col M j) l)

private def place (b : Int) (m : Nat) := b^(3^m-1)

private theorem Code.bounds {b x v C : Int} {m n : Nat}
    (h : Code b m n x v C) (hn : n ≤ 2*m+1) (hb : 0 < b) :
    ∃ u k : Int, v=2^m*u ∧ -C ≤ u ∧ u ≤ C ∧
      -(C*place b m) ≤ b*(x-place b m*(u+b*k)) ∧
      b*(x-place b m*(u+b*k)) ≤ C*place b m := by
  have hp : 0 < place b m := Int.pow_pos hb
  induction h with
  | @plus x y v t C D h k ih ik =>
    obtain ⟨p,q,hp1,hp2,hp3,hp4,hp5⟩ := ih
    obtain ⟨r,s,hr1,hr2,hr3,hr4,hr5⟩ := ik
    refine ⟨p+r,q+s,by rw [hp1,hr1,Int.mul_add],by omega,by omega,?_⟩
    rw [Int.add_mul,show b*(x+y-place b m*(p+r+b*(q+s)))=
      b*(x-place b m*(p+b*q))+b*(y-place b m*(r+b*s)) by grind only]
    omega
  | mono w e _ =>
    have ha : -mag w ≤ w ∧ w ≤ mag w ∧ 0 ≤ mag w := by unfold mag; omega
    have h0 := Int.mul_nonneg ha.2.2 (Int.le_of_lt hp)
    have pos : 0 < 3^m := Nat.pow_pos (by decide)
    by_cases he : e+1=3^m
    · rw [ite_eq_left ⟨hn,he⟩]
      refine ⟨w,0,rfl,ha.1,ha.2.1,?_⟩
      simp only [Int.mul_zero,Int.add_zero,show b^e=place b m by
        unfold place;rw [← he];rfl,Int.mul_comm w,Int.sub_self]
      omega
    rw [ite_eq_right (fun h => he h.2)]
    by_cases high : 3^m ≤ e
    · refine ⟨0,w*b^(e-3^m),by simp,by omega,by omega,?_⟩
      have ew : w*b^e = place b m*(0+b*(w*b^(e-3^m))) := by
        have ep : b^e = b^(3^m-1)*b*b^(e-3^m) := by
          rw [← Int.pow_succ,← Int.pow_add,show 3^m-1+1+(e-3^m)=e by omega]
        rw [ep,Int.zero_add]; unfold place; ac_rfl
      rw [ew,Int.sub_self,Int.mul_zero]; omega
    · refine ⟨0,0,by simp,by omega,by omega,?_⟩
      have hm : b^(e+1) ≤ place b m := by
        have hs : place b m = b^(e+1)*b^(3^m-1-(e+1)) := by
          unfold place; rw [← Int.pow_add,show e+1+(3^m-1-(e+1))=3^m-1 by omega]
        rw [hs]
        have pos' : 0 < b^(3^m-1-(e+1)) := Int.pow_pos hb
        simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left
          (show 1 ≤ b^(3^m-1-(e+1)) by omega) (Int.pow_nonneg (n:=b) (m:=e+1) (by omega))
      have hi := Int.mul_le_mul_of_nonneg_right ha.2.1 (Int.pow_nonneg (n:=b) (m:=e+1) (by omega))
      have lo := Int.mul_le_mul_of_nonneg_right ha.1 (Int.pow_nonneg (n:=b) (m:=e+1) (by omega))
      have big := Int.mul_le_mul_of_nonneg_left hm ha.2.2
      rw [Int.neg_mul] at lo
      simp only [Int.mul_zero,Int.add_zero,Int.sub_zero]
      rw [show b*(w*b^e) = w*b^(e+1) by rw [Int.pow_succ];ac_rfl]
      omega

/-- Round to the nearest integer at the selected digit and read its signed
residue, centered in [-C,C]. -/
private def readDigit (b : Int) (m : Nat) (C x : Int) :=
  let D := place b m
  let q := (2*x+D)/(2*D)
  2^m*((q+C)%b-C)

private theorem Code.read {b x v C : Int} {m n : Nat}
    (h : Code b m n x v C) (hn : n ≤ 2*m+1) (hb : 0 < b) (hc : 2*C < b) :
    readDigit b m C x = v := by
  obtain ⟨u,k,hv,hl,hu,ha,hd⟩ := h.bounds hn hb
  let D := place b m
  have hp : 0 < D := Int.pow_pos hb
  have ex := Int.mul_lt_mul_of_pos_right hc hp
  rw [Int.mul_assoc] at ex
  have lt : 0 ≤ 2*(x-D*(u+b*k))+D := by
    apply Int.le_of_mul_le_mul_left _ hb
    rw [Int.mul_zero,Int.mul_add,Int.mul_left_comm b 2]
    unfold D at *; omega
  have rt : 2*(x-D*(u+b*k))+D < 2*D := by
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hb)
    rw [Int.mul_add,Int.mul_left_comm b 2,Int.mul_left_comm b 2]
    unfold D at *; omega
  have eq : (2*x+D)/(2*D)=u+b*k := by
    rw [show 2*x+D=2*(x-D*(u+b*k))+D+2*D*(u+b*k) by grind only,
      Int.add_mul_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt lt rt,Int.zero_add]
  change 2^m*((((2*x+D)/(2*D))+C)%b-C)=v
  rw [eq,show u+b*k+C=u+C+b*k by omega,Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega),Int.add_sub_cancel,hv]

private def width (C : Int) := C.natAbs.log2+2
private def radix (C : Int) : Int := 2^width C

private theorem radix_large (C : Int) : 0 < radix C ∧ 2*C < radix C := by
  have t : C.natAbs < 2^(C.natAbs.log2+1) := Nat.lt_log2_self
  unfold radix width
  rw [← show ((2:Nat):Int) = 2 by rfl,←Int.natCast_pow,Nat.pow_succ]
  omega

private def unpack (m : Nat) (C x : Int) :=
  let s := width C*(3^m-1)
  let q := ((x <<< 1) + ((1:Int) <<< s)) >>> (s+1)
  2^m*((q+C)%radix C-C)

private theorem unpack_eq (m : Nat) (C x : Int) :
    unpack m C x = readDigit (radix C) m C x := by
  simp only [unpack,Int.shiftLeft_eq,Int.shiftRight_eq_div_pow,Int.natCast_pow,
    readDigit,place,radix,Int.one_mul,Int.pow_mul,Int.pow_succ' _ (width C*(3^m-1))]
  rw [show x*(2:Int)^1=2*x by grind only]
  rfl

private def batch (M : Mat) (t : Nat) (c r : List Nat) :=
  let C := rp (norm M (col M t) c) r
  let b := radix C
  unpack c.length C (rp (line M (col M t) c b) r)

private theorem batch_eq (M : Mat) (t : Nat) (c r : List Nat) (h : r.length ≤ 2*c.length+1) :
    batch M t c r = withCenter M t c r := by
  unfold batch
  rw [unpack_eq]
  exact (pack _ _ _ _ _).read h (radix_large _).1 (radix_large _).2

set_option maxRecDepth 10000
set_option maxHeartbeats 50000000

private theorem dup_len (c : List Nat) : (dup c).length=2*c.length := by
  induction c with
  | nil => rfl
  | cons j c ih => simp only [dup,List.length_cons,ih]; omega

private def leaf (t : Nat) (u v : List Nat) :=
  if 2*u.length = t ∧ 2*v.length = t then
    batch (evenRows (2*t)) t u (List.range (t+1)) *
    batch (oddRows (2*t)) t v (List.range t)
  else 0

private def branches (t : Nat) : List Nat → List Nat → List Nat → Int
| [], u, v => leaf t u v
| j::js, u, v => branches t js (j::u) v - branches t js u (j::v)

private theorem branches_eq (t : Nat) (l u v : List Nat) :
    distribute (fun a b =>
      J (evenRows (2*t)) a (List.range (t+1)) * J (oddRows (2*t)) b (List.range t))
      l (dup u ++ [t]) (dup v) = branches t l u v := by
  induction l generalizing u v with
  | nil =>
    rw [distribute,branches,leaf]
    split
    · rename_i he
      rw [batch_eq _ _ _ _ (by simp;omega),batch_eq _ _ _ _ (by simp;omega)]
      unfold withCenter add
      rw [degree _ (dup u) _ (by simp [dup_len];omega),
        degree _ (dup v ++ [t]) _ (by simp [dup_len];omega),Int.zero_add,Int.add_zero]
    · rename_i hn
      by_cases h : 2*u.length=t
      · rw [degree _ (dup v) _ (by simp [dup_len];omega),Int.mul_zero]
      · rw [degree _ (dup u ++ [t]) _ (by simp [dup_len];omega),Int.zero_mul]
  | cons j l ih => rw [distribute,branches,← ih,← ih]; rfl

/-- A uniform reduction for odd orders. The integer operations in each
leaf are exact, including the signed extraction from the packed product. -/
def packedSum (t : Nat) := branches t (List.range t) [] []

theorem packed_reduction (t : Nat) : perm (2*t+1) (K (2*t)) = packedSum t := by
  rw [join_J]
  exact branches_eq t _ [] []

/-! ## Finite certificates

Keep the kernel's working set bounded by proving the subtrees separately.
The binary suffix records, in order, which of the initial mirrored pairs
go to the even rows (0) and which go to the odd rows (1). All numerical
subtotals are checked by the kernel against the formulas above. -/

private theorem merge {t j : Nat} {c u v : List Nat} {x y : Int}
    (h : branches t c (j::u) v = x) (k : branches t c u (j::v) = y) :
    branches t (j::c) u v = x-y := by rw [branches,h,k]

theorem order13 : perm 13 (K 12) = 292718885826099937280 := by
  rw [packed_reduction 6]
  decide +kernel

theorem order21 : perm 21 (K 20) =
    9835850520212342615759816040579413208770643952444693807104 := by
  rw [packed_reduction 10]
  decide +kernel

private theorem g25_0000 : branches 12 [4,5,6,7,8,9,10,11] [3,2,1,0] [] =
    -43405525245886941235539279772469490548556492468869619163042579250745419032525012992 := by decide +kernel

private theorem g25_0001 : branches 12 [4,5,6,7,8,9,10,11] [2,1,0] [3] =
    -44178372319844618391224525718575210849447032285245013244152320523901505212038250496 := by decide +kernel

private theorem g25_0010 : branches 12 [4,5,6,7,8,9,10,11] [3,1,0] [2] =
    4229886825877802571856780855835278752632274492364193159484936852824589698259222528 := by decide +kernel

private theorem g25_0011 : branches 12 [4,5,6,7,8,9,10,11] [1,0] [3,2] =
    -118723446498258229194763173841631597039127888330523828164634777979579315272644820992 := by decide +kernel

private theorem g25_0100 : branches 12 [4,5,6,7,8,9,10,11] [3,2,0] [1] =
    -86181384273409919447964539585902321475028108677720272109851044728884665856290717696 := by decide +kernel

private theorem g25_0101 : branches 12 [4,5,6,7,8,9,10,11] [2,0] [3,1] =
    54755120807386228772046323341783614520355677546951709206991080289547094911042453504 := by decide +kernel

private theorem g25_0110 : branches 12 [4,5,6,7,8,9,10,11] [3,0] [2,1] =
    101596631094920493557101995450127925518812782355282757332332684365780694069032255488 := by decide +kernel

private theorem g25_0111 : branches 12 [4,5,6,7,8,9,10,11] [0] [3,2,1] =
    -98576334409324658456956037650335156973737674111128035376173744941633120310499737600 := by decide +kernel

private theorem g25_1000 : branches 12 [4,5,6,7,8,9,10,11] [3,2,1] [0] =
    334074149433234325636130014422391249922319898661861816667046155670816740329933242368 := by decide +kernel

private theorem g25_1001 : branches 12 [4,5,6,7,8,9,10,11] [2,1] [3,0] =
    176281576092762340705343205163805439641307953369317864880603710267028697490781110272 := by decide +kernel

private theorem g25_1010 : branches 12 [4,5,6,7,8,9,10,11] [3,1] [2,0] =
    304166090555074433682617884151539545309237999699584070263895912487556861879151230976 := by decide +kernel

private theorem g25_1011 : branches 12 [4,5,6,7,8,9,10,11] [1] [3,2,0] =
    -254994297167431633276110749846425416475522478531473030583959656787649083125792768 := by decide +kernel

private theorem g25_1100 : branches 12 [4,5,6,7,8,9,10,11] [3,2] [1,0] =
    621824034872506492160683825332970402227363374155265936448698524807199913911393452032 := by decide +kernel

private theorem g25_1101 : branches 12 [4,5,6,7,8,9,10,11] [2] [3,1,0] =
    105248920419227897834538046222665484287452991715052571100351546468425620118105489408 := by decide +kernel

private theorem g25_1110 : branches 12 [4,5,6,7,8,9,10,11] [3] [2,1,0] =
    -320894580576026532727598757800455501649644888175659791183339591439825577579441553408 := by decide +kernel

private theorem g25_1111 : branches 12 [4,5,6,7,8,9,10,11] [] [3,2,1,0] =
    38282973347523123656873935944367848663394245707683313324621250703348759730344427520 := by decide +kernel

theorem order25 : perm 25 (K 24) =
    1241310164223461076718859845774716291694715712893698208146683827989102855581673193472 := by
  rw [packed_reduction 12]
  have result := (merge (merge (merge (merge g25_0000 g25_0001) (merge g25_0010 g25_0011))
      (merge (merge g25_0100 g25_0101) (merge g25_0110 g25_0111)))
      (merge (merge (merge g25_1000 g25_1001) (merge g25_1010 g25_1011))
      (merge (merge g25_1100 g25_1101) (merge g25_1110 g25_1111))))
  exact result

private theorem g29_000000 : branches 14 [6,7,8,9,10,11,12,13] [5,4,3,2,1,0] [] =
    -65187392109065868803759523859242624202991333932395775498564540643144669692846353350101456290924720288065126400000 := by decide +kernel

private theorem g29_000001 : branches 14 [6,7,8,9,10,11,12,13] [4,3,2,1,0] [5] =
    -550533883152656353783595714798666497909218374092107197034696472580095259885613885121975847892864514064488857600000 := by decide +kernel

private theorem g29_000010 : branches 14 [6,7,8,9,10,11,12,13] [5,3,2,1,0] [4] =
    999808288683197374885320414738808564426825418298686813437026133423225282419946327626382016677657778051497328640000 := by decide +kernel

private theorem g29_000011 : branches 14 [6,7,8,9,10,11,12,13] [3,2,1,0] [5,4] =
    96079786272343132241788839730657505808376846657094947679139656576580586493296044242114113137606859483470888960000 := by decide +kernel

private theorem g29_000100 : branches 14 [6,7,8,9,10,11,12,13] [5,4,2,1,0] [3] =
    520913119256910094074607962419984126906385992954993850981412487931381925582866757942833313958140815607722934272000 := by decide +kernel

private theorem g29_000101 : branches 14 [6,7,8,9,10,11,12,13] [4,2,1,0] [5,3] =
    -695031911970198618735165413699655819459213983868457835548372318287377566216642579855009820224861881705236004864000 := by decide +kernel

private theorem g29_000110 : branches 14 [6,7,8,9,10,11,12,13] [5,2,1,0] [4,3] =
    -513422766948489273486630516221740820355819529375259822431702925463449923773100869947945002122656769807031153459200 := by decide +kernel

private theorem g29_000111 : branches 14 [6,7,8,9,10,11,12,13] [2,1,0] [5,4,3] =
    448098125510181754901879515905034116265854101360736552056170589893549534048544281923074213364799810772243211878400 := by decide +kernel

private theorem g29_001000 : branches 14 [6,7,8,9,10,11,12,13] [5,4,3,1,0] [2] =
    -128934279237881303403353113425455284816289308053203295613248363285802993609983986945078876606659444433901060096000 := by decide +kernel

private theorem g29_001001 : branches 14 [6,7,8,9,10,11,12,13] [4,3,1,0] [5,2] =
    727194911273856607291262506110056446632452076375982087623229805424397397604289139670120345664249748394325573632000 := by decide +kernel

private theorem g29_001010 : branches 14 [6,7,8,9,10,11,12,13] [5,3,1,0] [4,2] =
    501845502334873573143727160459552459129787343533405684624427958748043275449860596343638000236363610959761322803200 := by decide +kernel

private theorem g29_001011 : branches 14 [6,7,8,9,10,11,12,13] [3,1,0] [5,4,2] =
    -189031734307315192163102331812904281681617387524530096418974442666432075266733622001444542570374987313287738163200 := by decide +kernel

private theorem g29_001100 : branches 14 [6,7,8,9,10,11,12,13] [5,4,1,0] [3,2] =
    498603996054772478365909217494546415015921155244465949482119053913201014975256840290395837024887033201283825664000 := by decide +kernel

private theorem g29_001101 : branches 14 [6,7,8,9,10,11,12,13] [4,1,0] [5,3,2] =
    327157884042557874316026468889218601981558266804799177792007240569876940901395247534190610721064880385457913856000 := by decide +kernel

private theorem g29_001110 : branches 14 [6,7,8,9,10,11,12,13] [5,1,0] [4,3,2] =
    -302020022415624196184428228594863439180140209646940936545042332300233884544159265055128092881816795997969947033600 := by decide +kernel

private theorem g29_001111 : branches 14 [6,7,8,9,10,11,12,13] [1,0] [5,4,3,2] =
    323979494411872499450380358690339658897913604573302495193709411925773232037444527176450674711767202076615612825600 := by decide +kernel

private theorem g29_010000 : branches 14 [6,7,8,9,10,11,12,13] [5,4,3,2,0] [1] =
    409690874048162130184929893306860008682417307301612169641454408654007157565565602484284667603732007321996361728000 := by decide +kernel

private theorem g29_010001 : branches 14 [6,7,8,9,10,11,12,13] [4,3,2,0] [5,1] =
    -184066079452637968816485505367372627834039290532977254447056163388345099119840170703860888967135289605913313280000 := by decide +kernel

private theorem g29_010010 : branches 14 [6,7,8,9,10,11,12,13] [5,3,2,0] [4,1] =
    -181949067377703025384581707655130246321210966296221949145935232645143448491691053238635961348395935860504972492800 := by decide +kernel

private theorem g29_010011 : branches 14 [6,7,8,9,10,11,12,13] [3,2,0] [5,4,1] =
    -406844288013787663318591877491158554035206630947086699906204932723217744133648532877874356999489653879583486771200 := by decide +kernel

private theorem g29_010100 : branches 14 [6,7,8,9,10,11,12,13] [5,4,2,0] [3,1] =
    -296464394992310225502007215846045285690748498625556904219425506731242259165763128196113445508010360788082281676800 := by decide +kernel

private theorem g29_010101 : branches 14 [6,7,8,9,10,11,12,13] [4,2,0] [5,3,1] =
    372229690916337293538864573830070159844981773647456129102689574776636506400282649275579769897178951823673115279360 := by decide +kernel

private theorem g29_010110 : branches 14 [6,7,8,9,10,11,12,13] [5,2,0] [4,3,1] =
    17698058487357644434204522164009754899666487136788802089629479718943344001726269201458199488364464039399849459712 := by decide +kernel

private theorem g29_010111 : branches 14 [6,7,8,9,10,11,12,13] [2,0] [5,4,3,1] =
    51026038255327104629321975481994120002875644570710381286509027144006027580384738743732691560000977764785321934848 := by decide +kernel

private theorem g29_011000 : branches 14 [6,7,8,9,10,11,12,13] [5,4,3,0] [2,1] =
    14260735627807075480510498589346886561492966108372730661649215513153108273340365902490146523815101786562651750400 := by decide +kernel

private theorem g29_011001 : branches 14 [6,7,8,9,10,11,12,13] [4,3,0] [5,2,1] =
    201818720758437062775903220218842842520153810283431436931474046370007609493629952112641266877102723126435606691840 := by decide +kernel

private theorem g29_011010 : branches 14 [6,7,8,9,10,11,12,13] [5,3,0] [4,2,1] =
    -477429836738984204203126375158333105487248172466943177357233740023847671850021840066929219429758033735925117222912 := by decide +kernel

private theorem g29_011011 : branches 14 [6,7,8,9,10,11,12,13] [3,0] [5,4,2,1] =
    -254637748477270420786602066358876898876973873143423908739979621145734494088417604170343885640650145544405000388608 := by decide +kernel

private theorem g29_011100 : branches 14 [6,7,8,9,10,11,12,13] [5,4,0] [3,2,1] =
    -864584754737244876705819924894116148366539372126162135598987734016641031783418189161426444467529311110098321408000 := by decide +kernel

private theorem g29_011101 : branches 14 [6,7,8,9,10,11,12,13] [4,0] [5,3,2,1] =
    -131781567900639371742612351731877599791649398997137062257329179001547006583320780779020465811652056444997468160000 := by decide +kernel

private theorem g29_011110 : branches 14 [6,7,8,9,10,11,12,13] [5,0] [4,3,2,1] =
    618527048737309229530076537122917590377200179389099897185828734990915116900037348666734147713317878606588595404800 := by decide +kernel

private theorem g29_011111 : branches 14 [6,7,8,9,10,11,12,13] [0] [5,4,3,2,1] =
    -177936630802383454854212431263416851088782910882399975116574758606141138141688941742876823458928416248915663257600 := by decide +kernel

private theorem g29_100000 : branches 14 [6,7,8,9,10,11,12,13] [5,4,3,2,1] [0] =
    4091897655116420592752279332671962651867561801185133563645228623761418454597619155779532055051326440842723328000 := by decide +kernel

private theorem g29_100001 : branches 14 [6,7,8,9,10,11,12,13] [4,3,2,1] [5,0] =
    36785119994478851512842017359394069119557442095290776069455494010376425739075943115059691272377469377657700352000 := by decide +kernel

private theorem g29_100010 : branches 14 [6,7,8,9,10,11,12,13] [5,3,2,1] [4,0] =
    -38794729007449069543178885602030339748148016309724989407887899027699638470344687676520397703033632128305096294400 := by decide +kernel

private theorem g29_100011 : branches 14 [6,7,8,9,10,11,12,13] [3,2,1] [5,4,0] =
    336786589187968279135543770918361194072731744607854299879701053141163157079742666940963968325821390775194432307200 := by decide +kernel

private theorem g29_100100 : branches 14 [6,7,8,9,10,11,12,13] [5,4,2,1] [3,0] =
    -812906522446426191501617947282146116084346740002562543880726537907444168101261945045494412658616782825070159462400 := by decide +kernel

private theorem g29_100101 : branches 14 [6,7,8,9,10,11,12,13] [4,2,1] [5,3,0] =
    -516742005097845414833285021873847286296473180483271853560373705572261365162337150388221956235148802656207173058560 := by decide +kernel

private theorem g29_100110 : branches 14 [6,7,8,9,10,11,12,13] [5,2,1] [4,3,0] =
    346835215647278051350564580405715704914827374708780962722417086361617610588443110887293506591175220905484377653248 := by decide +kernel

private theorem g29_100111 : branches 14 [6,7,8,9,10,11,12,13] [2,1] [5,4,3,0] =
    181841867543596032781216672701200652111928558473066788253151969945387781151885745293636543169337486926981682429952 := by decide +kernel

private theorem g29_101000 : branches 14 [6,7,8,9,10,11,12,13] [5,4,3,1] [2,0] =
    608988812716627072876490725082856373505948603105708895647838847406413619859961024530779662670673588809966498611200 := by decide +kernel

private theorem g29_101001 : branches 14 [6,7,8,9,10,11,12,13] [4,3,1] [5,2,0] =
    449285877343607509898604694088017822782344735574874420509849576890878346566589339139187321223188045870530098626560 := by decide +kernel

private theorem g29_101010 : branches 14 [6,7,8,9,10,11,12,13] [5,3,1] [4,2,0] =
    756041234738963424767242066829030754114764399089744498835185746020956028351104639120745732479036310912224683098112 := by decide +kernel

private theorem g29_101011 : branches 14 [6,7,8,9,10,11,12,13] [3,1] [5,4,2,0] =
    372222897951448201249951220515418822265026508895687091017575112452246046278681215838018690144197488430463527682048 := by decide +kernel

private theorem g29_101100 : branches 14 [6,7,8,9,10,11,12,13] [5,4,1] [3,2,0] =
    7565521305611056781432388433134138098103160173893479779151208669320281717966590180760009288373061796772184064000 := by decide +kernel

private theorem g29_101101 : branches 14 [6,7,8,9,10,11,12,13] [4,1] [5,3,2,0] =
    189106858172007346137945837749471754235282649136826295579052319560223952575418682918949594724569012848524525568000 := by decide +kernel

private theorem g29_101110 : branches 14 [6,7,8,9,10,11,12,13] [5,1] [4,3,2,0] =
    -427835480915531358406646283874158310312897755620822128010898281722686504302077453735095142399313248214171045068800 := by decide +kernel

private theorem g29_101111 : branches 14 [6,7,8,9,10,11,12,13] [1] [5,4,3,2,0] =
    85494182456431199698976193434548311996757012767910965367033047959089109720131388802818584064757206981282680012800 := by decide +kernel

private theorem g29_110000 : branches 14 [6,7,8,9,10,11,12,13] [5,4,3,2] [1,0] =
    671872702751347698198021630180097653613296070456908006041287945565470073986644799046362807427524400224942424064000 := by decide +kernel

private theorem g29_110001 : branches 14 [6,7,8,9,10,11,12,13] [4,3,2] [5,1,0] =
    -221861024240741993849475318068595533754777753072589221354524238750728748125512455556594375832010466765182074880000 := by decide +kernel

private theorem g29_110010 : branches 14 [6,7,8,9,10,11,12,13] [5,3,2] [4,1,0] =
    129926094468968316800379649244494897564102206006802038838305517694837618403096930517024338449657095472279873126400 := by decide +kernel

private theorem g29_110011 : branches 14 [6,7,8,9,10,11,12,13] [3,2] [5,4,1,0] =
    -917613470450023634903563276971193999050760557820795739071793266719055833447363982793484358653780079656607049318400 := by decide +kernel

private theorem g29_110100 : branches 14 [6,7,8,9,10,11,12,13] [5,4,2] [3,1,0] =
    -297141293837658275616151959396137005243807071667059454429011277656998084165363768424815631464953959408325361664000 := by decide +kernel

private theorem g29_110101 : branches 14 [6,7,8,9,10,11,12,13] [4,2] [5,3,1,0] =
    -490265549558840010269317057101931102266705750611736875186809445443526965984983902392824236157791541187401744384000 := by decide +kernel

private theorem g29_110110 : branches 14 [6,7,8,9,10,11,12,13] [5,2] [4,3,1,0] =
    -1437251699112959078838827910316508448256407507401368365554117023788660560094139269431745488913942467682155416780800 := by decide +kernel

private theorem g29_110111 : branches 14 [6,7,8,9,10,11,12,13] [2] [5,4,3,1,0] =
    -156880144352373495749980536919671210588473328283998978898604108289591257895428996839607843591066214005742973747200 := by decide +kernel

private theorem g29_111000 : branches 14 [6,7,8,9,10,11,12,13] [5,4,3] [2,1,0] =
    -327084350258099912480627671715281052120057731658478132710623118745297923998286437940391462765985898597330190336000 := by decide +kernel

private theorem g29_111001 : branches 14 [6,7,8,9,10,11,12,13] [4,3] [5,2,1,0] =
    -601209307200533875568776022403867118597309075127956355963065474678196038772977948042801601740154918743113203712000 := by decide +kernel

private theorem g29_111010 : branches 14 [6,7,8,9,10,11,12,13] [5,3] [4,2,1,0] =
    453055673322260118472268249502283366271024567593294480658537420555399685990370914105479692436018814820757903769600 := by decide +kernel

private theorem g29_111011 : branches 14 [6,7,8,9,10,11,12,13] [3] [5,4,2,1,0] =
    -85931756553164383174629149746335867788908604661355211838943538532575237084918504114697929002578423878546934988800 := by decide +kernel

private theorem g29_111100 : branches 14 [6,7,8,9,10,11,12,13] [5,4] [3,2,1,0] =
    830675594504364212954612726346993323835593634859426717235201935077791422875966915922352400086869675980147916800000 := by decide +kernel

private theorem g29_111101 : branches 14 [6,7,8,9,10,11,12,13] [4] [5,3,2,1,0] =
    14698451993542795175959346339630253770175255187779475659646976862978055399748182371888424549852943143560806400000 := by decide +kernel

private theorem g29_111110 : branches 14 [6,7,8,9,10,11,12,13] [5] [4,3,2,1,0] =
    4590981442307882244714248618344557753404282805660409054533038504118402206613909454130843957511888138236067840000 := by decide +kernel

private theorem g29_111111 : branches 14 [6,7,8,9,10,11,12,13] [] [5,4,3,2,1,0] =
    1453134976146165427513534449698047914263225407498128736577829953489067905139454319883462531512381013240053760000 := by decide +kernel

theorem order29 : perm 29 (K 28) =
    -1600672317216816037783458110682947866440662056137120406246661356146870253882593321666770979479132099244312357765120 := by
  rw [packed_reduction 14]
  have result := (merge (merge (merge (merge (merge (merge g29_000000 g29_000001) (merge g29_000010 g29_000011))
      (merge (merge g29_000100 g29_000101) (merge g29_000110 g29_000111)))
      (merge (merge (merge g29_001000 g29_001001) (merge g29_001010 g29_001011))
      (merge (merge g29_001100 g29_001101) (merge g29_001110 g29_001111))))
      (merge (merge (merge (merge g29_010000 g29_010001) (merge g29_010010 g29_010011))
      (merge (merge g29_010100 g29_010101) (merge g29_010110 g29_010111)))
      (merge (merge (merge g29_011000 g29_011001) (merge g29_011010 g29_011011))
      (merge (merge g29_011100 g29_011101) (merge g29_011110 g29_011111)))))
      (merge (merge (merge (merge (merge g29_100000 g29_100001) (merge g29_100010 g29_100011))
      (merge (merge g29_100100 g29_100101) (merge g29_100110 g29_100111)))
      (merge (merge (merge g29_101000 g29_101001) (merge g29_101010 g29_101011))
      (merge (merge g29_101100 g29_101101) (merge g29_101110 g29_101111))))
      (merge (merge (merge (merge g29_110000 g29_110001) (merge g29_110010 g29_110011))
      (merge (merge g29_110100 g29_110101) (merge g29_110110 g29_110111)))
      (merge (merge (merge g29_111000 g29_111001) (merge g29_111010 g29_111011))
      (merge (merge g29_111100 g29_111101) (merge g29_111110 g29_111111))))))
  exact result

/-! ## Exact valuations and nonvanishing -/

/-- The two divisibility assertions specify the first nonzero binary digit. -/
def Sharp (z : Int) (e : Nat) :=
  (2:Int)^e ∣ z ∧ ¬ (2:Int)^(e+1) ∣ z

theorem exact_sharp {z : Int} {e : Nat} (h : Exact z e) : Sharp z e := by
  obtain ⟨w,rfl⟩ := h
  refine ⟨Int.dvd_mul_right _ _,?_⟩
  rw [Int.pow_succ]
  intro hv
  have := Int.dvd_of_mul_dvd_mul_left (Int.pow_ne_zero (by decide)) hv
  omega

theorem exact_nonzero {z : Int} {e : Nat} (h : Exact z e) : z ≠ 0 := by
  intro hz
  exact (exact_sharp h).2 (by rw [hz]; exact Int.dvd_zero _)

theorem valuation13 : Exact (perm 13 (K 12)) 20 := by
  rw [order13]
  exact ⟨139579241669702,by decide +kernel⟩

theorem sharp13 : Sharp (perm 13 (K 12)) 20 := exact_sharp valuation13

theorem nonzero13 : perm 13 (K 12) ≠ 0 := exact_nonzero valuation13

theorem valuation21 : Exact (perm 21 (K 20)) 48 := by
  rw [order21]
  exact ⟨17471980342897706278932574336301210153924479,by decide +kernel⟩

theorem sharp21 : Sharp (perm 21 (K 20)) 48 := exact_sharp valuation21

theorem nonzero21 : perm 21 (K 20) ≠ 0 := exact_nonzero valuation21

theorem valuation25 : Exact (perm 25 (K 24)) 54 := by
  rw [order25]
  exact ⟨34453278125553018404993439621062275893112905958240394181565475428516,by decide +kernel⟩

theorem sharp25 : Sharp (perm 25 (K 24)) 54 := exact_sharp valuation25

theorem nonzero25 : perm 25 (K 24) ≠ 0 := exact_nonzero valuation25

theorem valuation29 : Exact (perm 29 (K 28)) 55 := by
  rw [order29]
  exact ⟨-22213790768177644166284896857829043537733455184428615989492857787186295330275527827129252992898358,by decide +kernel⟩

theorem sharp29 : Sharp (perm 29 (K 28)) 55 := exact_sharp valuation29

theorem nonzero29 : perm 29 (K 28) ≠ 0 := exact_nonzero valuation29

/-- Restatement using the direct sum over labelled permutations and the
alternating binomial sum for each Krawtchouk entry. -/
def term (n : Nat) := permDirect n (K_binom (n-1))

theorem term_eq (n : Nat) : term n = perm n (K (n-1)) := by
  unfold term
  rw [perm_eq_permDirect,show K (n-1)=K_binom (n-1) by
    funext i j; exact K_eq_binomSum _ _ _]

theorem frontier_direct :
    Exact (term 13) 20 ∧ Exact (term 21) 48 ∧
    Exact (term 25) 54 ∧ Exact (term 29) 55 := by
  simp only [term_eq]
  exact ⟨valuation13, valuation21, valuation25, valuation29⟩

theorem triple_bound_direct (k : Nat) :
    (2:Int)^(10*2^k - 6*2^(k-((k+1)/2)) - 3*2^((k+1)/2) - 2*((k+1)/2)) ∣
      term (3*2^k+1) := by
  rw [term_eq,Nat.add_sub_cancel]
  exact triple_divisibility _ _ (by omega)

#print axioms K_eq_binomSum
#print axioms perm_eq_permDirect
#print axioms triple_divisibility
#print axioms triple_even_bound
#print axioms triple_odd_bound
#print axioms packed_reduction
#print axioms order13
#print axioms order21
#print axioms order25
#print axioms order29
#print axioms exact_sharp
#print axioms exact_nonzero
#print axioms valuation13
#print axioms sharp13
#print axioms nonzero13
#print axioms valuation21
#print axioms sharp21
#print axioms nonzero21
#print axioms valuation25
#print axioms sharp25
#print axioms nonzero25
#print axioms valuation29
#print axioms sharp29
#print axioms nonzero29
#print axioms term_eq
#print axioms frontier_direct
#print axioms triple_bound_direct

end Krawtchouk.Odd.Triple
