import Std

/-!
# DC load flow, power transfer factors and single line outages

All vectors are functions on finite sets of independently labelled buses and
lines. An orientation fixes signs. Parallel lines are allowed. The distinct
endpoints hypothesis is necessary for strict positivity of a line's own
transfer factor. An outage uses the same line labels and sets one weight to
zero. The grounded system is solved over the rationals by finite elimination.
-/
namespace PowerFlowPTDF

abbrev Vec (n : Nat) := Fin n → Rat

def total : {n : Nat} → Vec n → Rat
  | 0, _ => 0
  | n+1, x => x 0 + total (n := n) (fun i => x i.succ)

variable {n m : Nat}

def spike (a : Fin n) : Vec n := fun i => if i = a then 1 else 0
def trade (i j : Fin n) : Vec n := fun a => spike i a - spike j a
def mix (x : Vec n) (c : Rat) (y : Vec n) : Vec n := fun i => x i + c*y i
def dot (x y : Vec n) := total (fun i => x i * y i)

private theorem sum_congr {x y : Vec n} (h : ∀ i, x i = y i) :
    total x = total y := congrArg total (funext h)

private theorem sum_add (x y : Vec n) :
    total (fun i => x i + y i) = total x + total y := by
  induction n with
  | zero => simp [total, Rat.add_zero]
  | succ n ih =>
    simp only [total, ih (fun i => x i.succ) (fun i => y i.succ)]
    grind only

private theorem sum_sub (x y : Vec n) :
    total (fun i => x i - y i) = total x - total y := by
  induction n with
  | zero => simp [total, Rat.sub_self]
  | succ n ih =>
    simp only [total, ih (fun i => x i.succ) (fun i => y i.succ)]
    grind only

private theorem sum_scale (c : Rat) (x : Vec n) :
    total (fun i => c * x i) = c * total x := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total, ih (fun i => x i.succ), Rat.mul_add]

private theorem sum_zero (n : Nat) : total (n := n) (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total, ih, Rat.add_zero]

private theorem sum_swap (f : Fin n → Fin m → Rat) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  induction n with
  | zero => simp [total, sum_zero]
  | succ n ih =>
    simpa only [total, sum_add] using
      congrArg (total (f 0) + ·) (ih (fun i => f i.succ))

private theorem sum_spike (a : Fin n) (x : Vec n) :
    total (fun i => x i * spike a i) = x a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
    · simp [total, spike, Fin.succ_ne_zero, sum_zero, Rat.add_zero]
    · simpa [total, spike, Ne.symm (Fin.succ_ne_zero j), Rat.zero_add] using
        ih j (fun i => x i.succ)

private theorem sum_nonneg {x : Vec n} (h : ∀ i, 0 ≤ x i) : 0 ≤ total x := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih => exact Rat.add_nonneg (h 0) (ih (x := fun i => x i.succ) (fun i => h _))

private theorem sum_eq_zero {x : Vec n} (h : ∀ i, 0 ≤ x i)
    (hz : total x = 0) (i : Fin n) : x i = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have a := h 0
    have b := sum_nonneg (x := fun j => x j.succ) (fun j => h j.succ)
    simp only [total] at hz
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · grind only
    · exact ih (x := fun k => x k.succ) (fun k => h k.succ) (by grind only) j

private theorem sum_single {x : Vec n} (a : Fin n) (h : ∀ i, i ≠ a → x i = 0) :
    total x = x a := by
  rw [← sum_spike a x]
  apply sum_congr
  intro i
  by_cases hi : i = a
  · simp [spike, hi]
  · simp [h i hi]

private theorem dot_trade (x : Vec n) (i j : Fin n) :
    dot x (trade i j) = x i - x j := by
  change total (fun k => x k * (spike i k - spike j k)) = _
  have dist (a b c : Rat) : a*(b-c) = a*b - a*c := by grind only
  simp only [dist, sum_sub, sum_spike]

def Balanced (p : Vec n) := total p = 0

theorem balanced_trade (i j : Fin n) : Balanced (trade i j) := by
  simpa [Balanced, dot, Rat.sub_self] using dot_trade (fun _ => 1) i j

theorem balanced_mix {x y : Vec n} (hx : Balanced x) (c : Rat) (hy : Balanced y) :
    Balanced (mix x c y) := by
  unfold Balanced at *
  change total (fun i => x i + c*y i) = 0
  rw [sum_add, sum_scale, hx, hy, Rat.mul_zero, Rat.add_zero]

structure Graph (n m : Nat) where
  tail : Fin m → Fin n
  head : Fin m → Fin n
  distinct : ∀ e, tail e ≠ head e

/-- Undirected connectivity using only permitted lines. -/
inductive Reach (G : Graph n m) (allowed : Fin m → Prop) : Fin n → Fin n → Prop where
  | refl (i) : Reach G allowed i i
  | edge (e) : allowed e → Reach G allowed (G.tail e) (G.head e)
  | symm {i j} : Reach G allowed i j → Reach G allowed j i
  | trans {i j k} : Reach G allowed i j → Reach G allowed j k → Reach G allowed i k

def Connected (G : Graph n m) := ∀ i j, Reach G (fun _ => True) i j
def After (G : Graph n m) (k : Fin m) := ∀ i j, Reach G (fun e => e ≠ k) i j
def Bridge (G : Graph n m) (k : Fin m) := ¬ After G k

/-- The edge can be completed into a cycle by a route avoiding that edge. -/
def OnCycle (G : Graph n m) (k : Fin m) :=
  Reach G (fun e => e ≠ k) (G.tail k) (G.head k)

variable {G : Graph n m} {b : Vec m} {k : Fin m}

private theorem reach_replace {s t : Fin m → Prop} {i j : Fin n}
    (w : Reach G s i j) (f : ∀ e, s e → Reach G t (G.tail e) (G.head e)) :
    Reach G t i j := by
  induction w with
  | refl a => exact .refl a
  | edge e h => exact f e h
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh

private theorem reach_eq {s : Fin m → Prop} {i j : Fin n} {x : Vec n}
    (w : Reach G s i j) (f : ∀ e, s e → x (G.tail e) = x (G.head e)) :
    x i = x j := by
  induction w with
  | refl => rfl
  | edge e h => exact f e h
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem cycle_iff_connected_after (hg : Connected G) : OnCycle G k ↔ After G k := by
  constructor
  · intro hc i j
    apply reach_replace (hg i j)
    intro e _
    by_cases h : e = k
    · subst e; exact hc
    · exact .edge e h
  · exact fun h => h _ _

theorem bridge_iff_no_cycle (hg : Connected G) : Bridge G k ↔ ¬ OnCycle G k :=
  not_congr (cycle_iff_connected_after hg).symm

def Positive (b : Vec m) := ∀ e, 0 < b e

/-- Also covers a network after an outage, retaining a zero-weight line. -/
structure Regular (G : Graph n m) (b : Vec m) : Prop where
  nonneg : ∀ e, 0 ≤ b e
  connected : ∀ i j, Reach G (fun e => 0 < b e) i j

theorem regular (hg : Connected G) (hb : Positive b) : Regular G b :=
  ⟨fun e => Rat.le_of_lt (hb e), fun i j =>
    reach_replace (hg i j) (fun e _ => .edge e (hb e))⟩

def outage (b : Vec m) (k : Fin m) : Vec m := fun e => if e = k then 0 else b e

private theorem outage_nn (hb : Positive b) (k e : Fin m) : 0 ≤ outage b k e := by
  unfold outage
  split
  · exact Rat.le_refl
  · exact Rat.le_of_lt (hb e)

theorem regular_after (hb : Positive b) (hk : ¬ Bridge G k) :
    Regular G (outage b k) := by
  have hf : After G k := Classical.byContradiction hk
  refine ⟨outage_nn hb k, fun i j => reach_replace (hf i j) ?_⟩
  intro e he
  exact Reach.edge e (by simpa [outage, he] using hb e)

/-! ## Incidence, Laplacian and energy -/

def incidence (G : Graph n m) (e : Fin m) := trade (G.tail e) (G.head e)
def diff (G : Graph n m) (x : Vec n) : Vec m := fun e => x (G.tail e) - x (G.head e)
def branch (G : Graph n m) (b : Vec m) (x : Vec n) : Vec m := fun e => b e * diff G x e
def divB (G : Graph n m) (f : Vec m) : Vec n :=
  fun i => total (fun e => incidence G e i * f e)
def lap (G : Graph n m) (b : Vec m) (x : Vec n) := divB G (branch G b x)

/-- Entries of Bᵀ diag(b) B. -/
def L (G : Graph n m) (b : Vec m) (i j : Fin n) :=
  total (fun e => incidence G e i * (b e * incidence G e j))

theorem lap_matrix (G : Graph n m) (b : Vec m) (x : Vec n) (i : Fin n) :
    lap G b x i = total (fun j => L G b i j * x j) := by
  unfold L
  simp only [Rat.mul_comm _ (x _), ← sum_scale]
  rw [sum_swap]
  apply sum_congr
  intro e
  change incidence G e i * (b e * diff G x e) = _
  rw [show diff G x e = dot x (incidence G e) from (dot_trade x _ _).symm]
  unfold dot
  rw [← sum_scale, ← sum_scale]
  apply sum_congr
  intro j
  grind only

theorem lap_symmetric (G : Graph n m) (b : Vec m) (i j : Fin n) : L G b i j = L G b j i := by
  apply sum_congr
  intro e
  grind only

theorem green (G : Graph n m) (x : Vec n) (f : Vec m) :
    dot x (divB G f) = dot (diff G x) f := by
  unfold dot divB
  simp only [← sum_scale]
  rw [sum_swap]
  apply sum_congr
  intro e
  rw [show diff G x e = dot x (incidence G e) from (dot_trade x _ _).symm]
  unfold dot
  rw [Rat.mul_comm _ (f e), ← sum_scale]
  apply sum_congr
  intro i
  grind only

theorem lap_balanced (G : Graph n m) (b : Vec m) (x : Vec n) : Balanced (lap G b x) := by
  simpa [Balanced, lap, dot, diff, Rat.sub_self, sum_zero] using green G (fun _ => 1) (branch G b x)

theorem branch_mix (G : Graph n m) (b : Vec m) (x : Vec n) (c : Rat) (y : Vec n) :
    branch G b (mix x c y) = mix (branch G b x) c (branch G b y) := by
  funext e
  unfold branch diff mix
  grind only

theorem lap_mix (G : Graph n m) (b : Vec m) (x : Vec n) (c : Rat) (y : Vec n) :
    lap G b (mix x c y) = mix (lap G b x) c (lap G b y) := by
  funext i
  rw [lap, branch_mix]
  unfold mix lap divB
  rw [← sum_scale, ← sum_add]
  apply sum_congr
  intro e
  grind only

theorem lap_energy (G : Graph n m) (b : Vec m) (x : Vec n) :
    dot x (lap G b x) = total (fun e => b e * (diff G x e)^2) := by
  rw [lap, green]
  apply sum_congr
  intro e
  unfold branch
  grind only

private theorem sqnn (x : Rat) : 0 ≤ x^2 := by
  rcases Rat.nonneg_total x with h | h
  · exact Rat.pow_nonneg h
  · rw [show x^2 = (-x)^2 by grind only]
    exact Rat.pow_nonneg h

theorem lap_nonneg (G : Graph n m) (hb : ∀ e, 0 ≤ b e) (x : Vec n) :
    0 ≤ dot x (lap G b x) := by
  rw [lap_energy]
  exact sum_nonneg (fun e => Rat.mul_nonneg (hb e) (sqnn _))

theorem grounded_positive (h : Regular G b) {r : Fin n} {x : Vec n}
    (hz : x r = 0) (hx : x ≠ (fun _ => 0)) : 0 < dot x (lap G b x) := by
  apply Rat.lt_of_le_of_ne (lap_nonneg G h.nonneg x)
  intro he
  rw [lap_energy] at he
  have hs := sum_eq_zero (fun e => Rat.mul_nonneg (h.nonneg e) (sqnn (diff G x e))) he.symm
  apply hx
  funext i
  refine Eq.trans (reach_eq (h.connected i r) ?_) hz
  intro e hp
  have q := hs e
  rw [Rat.mul_eq_zero, Rat.pow_succ, Rat.pow_one, Rat.mul_eq_zero] at q
  have t := (q.resolve_left (Rat.ne_of_gt hp)).elim id id
  unfold diff at t
  grind only

/-! ## Deleting the slack row and column -/

abbrev Free (r : Fin n) := {i : Fin n // i ≠ r}

def extend (r : Fin n) (y : Free r → Rat) : Vec n :=
  fun i => if h : i ≠ r then y ⟨i,h⟩ else 0

def freeSum (r : Fin n) (y : Free r → Rat) := total (extend r y)

def Lrr (G : Graph n m) (b : Vec m) (r : Fin n) (i j : Free r) := L G b i.val j.val

theorem reduced_symmetric (G : Graph n m) (b : Vec m) (r : Fin n) (i j : Free r) :
    Lrr G b r i j = Lrr G b r j i := lap_symmetric G b _ _

theorem reduced_action (G : Graph n m) (b : Vec m) (r : Fin n)
    (y : Free r → Rat) (i : Free r) :
    freeSum r (fun j => Lrr G b r i j * y j) = lap G b (extend r y) i.val := by
  rw [lap_matrix]
  apply sum_congr
  intro j
  by_cases h : j = r <;> simp [extend, h, Lrr]

theorem reduced_positive (hg : Connected G) (hb : Positive b) (r : Fin n)
    {y : Free r → Rat} (hy : y ≠ fun _ => 0) :
    0 < freeSum r (fun i => y i * freeSum r (fun j => Lrr G b r i j * y j)) := by
  have hz : extend r y r = 0 := by simp [extend]
  have hn : extend r y ≠ fun _ => 0 := by
    intro he
    apply hy
    funext i
    simpa [extend, i.property] using congrFun he i.val
  have he := grounded_positive (regular hg hb) hz hn
  simp only [reduced_action]
  suffices freeSum r (fun i => y i * lap G b (extend r y) i.val) =
      dot (extend r y) (lap G b (extend r y)) from this.symm ▸ he
  apply sum_congr
  intro i
  by_cases h : i = r <;> simp [extend, h]

/-! ## Grounded elimination

Solve successive principal systems. To enlarge a system, clear the old
rows of the new column using the previous solve. Its new diagonal entry
is exactly the energy of the clearing vector, hence strictly positive.
-/

private def PartialSolution (G : Graph n m) (b : Vec m) (r : Fin n)
    (d : Nat) (p x : Vec n) :=
  x r = 0 ∧ (∀ i : Fin n, d ≤ i.val → x i = 0) ∧
    (∀ i : Fin n, i.val < d → i ≠ r → lap G b x i = p i)

private theorem elimination (h : Regular G b) (r : Fin n) (d : Nat) (hd : d ≤ n)
    (p : Vec n) : ∃ x, PartialSolution G b r d p x := by
  induction d generalizing p with
  | zero =>
    exact ⟨fun _ => 0, rfl, fun _ _ => rfl, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ d ih =>
    let a : Fin n := ⟨d, hd⟩
    have ha : a.val = d := rfl
    have hi : d ≤ n := by omega
    obtain ⟨x, xr, xs, xe⟩ := ih hi p
    by_cases ar : a = r
    · refine ⟨x, xr, fun i hlo => xs i (by omega), fun i hlo ine => xe i ?_ ine⟩
      have hne : i.val ≠ a.val := fun he => ine ((Fin.ext he).trans ar)
      omega
    obtain ⟨y, yr, ys, ye⟩ := ih hi (lap G b (spike a))
    let z := mix (spike a) (-1) y
    have zr : z r = 0 := by simp [z, mix, yr, spike, Ne.symm ar, Rat.add_zero]
    have za : z a = 1 := by simp [z, mix, ys a (Nat.le_refl d), spike, Rat.add_zero]
    have zs (i : Fin n) (hlo : d+1 ≤ i.val) : z i = 0 := by
      have ine : i ≠ a := fun he => by subst i; omega
      simp [z, mix, ys i (by omega), spike, ine, Rat.add_zero]
    have ze (i : Fin n) (hlo : i.val < d) (ine : i ≠ r) : lap G b z i = 0 := by
      unfold z
      rw [lap_mix]
      change lap G b (spike a) i + (-1) * lap G b y i = 0
      rw [ye i hlo ine]
      grind only
    have pivot : 0 < lap G b z a := by
      have hn : z ≠ (fun _ => 0) := by intro he; rw [he] at za; exact (by decide : (0:Rat) ≠ 1) za
      have hp := grounded_positive h zr hn
      unfold dot at hp
      rw [sum_single a, za, Rat.one_mul] at hp
      · exact hp
      · intro i ine
        by_cases ir : i = r
        · rw [ir, zr, Rat.zero_mul]
        have hne : i.val ≠ a.val := fun he => ine (Fin.ext he)
        by_cases hlo : i.val < d
        · rw [ze i hlo ir, Rat.mul_zero]
        · rw [zs i (by omega), Rat.zero_mul]
    let c := (p a - lap G b x a) / lap G b z a
    refine ⟨mix x c z, ?_, ?_, ?_⟩
    · simp [mix, xr, zr, Rat.add_zero]
    · intro i hlo
      simp [mix, xs i (by omega), zs i hlo, Rat.add_zero]
    · intro i hlo ir
      rw [lap_mix]
      change lap G b x i + c * lap G b z i = p i
      by_cases he : i = a
      · subst i
        unfold c
        rw [Rat.div_mul_cancel (Rat.ne_of_gt pivot)]
        grind only
      · have hne : i.val ≠ a.val := fun hia => he (Fin.ext hia)
        have il : i.val < d := by omega
        rw [xe i il ir, ze i il ir, Rat.mul_zero, Rat.add_zero]


/-- The reference angle and all nodal equations, including the slack bus. -/
def DC (G : Graph n m) (b : Vec m) (r : Fin n) (p x : Vec n) :=
  x r = 0 ∧ lap G b x = p

variable {r : Fin n} {p q x y : Vec n}

theorem dc_exists (h : Regular G b) (r : Fin n) (hp : Balanced p) :
    ∃ x, DC G b r p x := by
  obtain ⟨x, xr, _, xe⟩ := elimination h r n (Nat.le_refl _) p
  refine ⟨x, xr, ?_⟩
  have he : total (fun i => lap G b x i - p i) = 0 := by
    rw [sum_sub, show total (lap G b x) = 0 from lap_balanced _ _ _, hp, Rat.sub_self]
  have hr (i : Fin n) (hi : i ≠ r) : lap G b x i - p i = 0 := by
    rw [xe i i.isLt hi, Rat.sub_self]
  rw [sum_single r hr] at he
  funext i
  by_cases hi : i = r
  · subst i; grind only
  · exact xe i i.isLt hi

theorem dc_unique (h : Regular G b) (hx : DC G b r p x) (hy : DC G b r p y) :
    x = y := by
  let z := mix x (-1) y
  have zr : z r = 0 := by simp [z, mix, hx.1, hy.1, Rat.zero_add]
  have ze : lap G b z = fun _ => 0 := by
    unfold z
    rw [lap_mix, hx.2, hy.2]
    funext i
    unfold mix
    grind only
  have hz : z = fun _ => 0 := by
    apply Classical.byContradiction
    intro hn
    have ht := grounded_positive h zr hn
    simp [dot, ze, sum_zero] at ht
  funext i
  have hi : x i + (-1)*y i = 0 := congrFun hz i
  grind only

/-- Angle and flow pair, unique at any chosen slack bus. -/
theorem dc_power_flow (hg : Connected G) (hb : Positive b) (r : Fin n) (hp : Balanced p) :
    ∃ x f, x r = 0 ∧ divB G f = p ∧ f = branch G b x ∧
      ∀ y g, y r = 0 → divB G g = p → g = branch G b y → y = x ∧ g = f := by
  have h := regular hg hb
  obtain ⟨x, hx⟩ := dc_exists h r hp
  refine ⟨x, branch G b x, hx.1, hx.2, rfl, ?_⟩
  rintro y _ yr ye rfl
  have he := dc_unique h (x := y) ⟨yr, ye⟩ hx
  exact ⟨he, congrArg (branch G b) he⟩

/-! ## The solution maps and slack invariance -/

noncomputable def angles (G : Graph n m) (b : Vec m) (r : Fin n) (p : Vec n) : Vec n := by
  classical
  exact if he : ∃ x, DC G b r p x then Classical.choose he else fun _ => 0

noncomputable def flows (G : Graph n m) (b : Vec m) (r : Fin n) (p : Vec n) : Vec m :=
  branch G b (angles G b r p)

theorem angles_spec (h : Regular G b) (r : Fin n) (hp : Balanced p) :
    DC G b r p (angles G b r p) := by
  have he := dc_exists h r hp
  unfold angles
  rw [dite_eq_left he]
  exact Classical.choose_spec he

theorem angles_mix (h : Regular G b) (r : Fin n) (hp : Balanced p) (c : Rat)
    (hq : Balanced q) :
    angles G b r (mix p c q) = mix (angles G b r p) c (angles G b r q) := by
  have hx := angles_spec h r hp
  have hy := angles_spec h r hq
  apply dc_unique h (angles_spec h r (balanced_mix hp c hq))
  constructor
  · simp [mix, hx.1, hy.1, Rat.add_zero]
  · rw [lap_mix, hx.2, hy.2]

theorem flows_mix (h : Regular G b) (r : Fin n) (hp : Balanced p) (c : Rat)
    (hq : Balanced q) :
    flows G b r (mix p c q) = mix (flows G b r p) c (flows G b r q) := by
  unfold flows
  rw [angles_mix h r hp c hq, branch_mix]

theorem flows_linear (h : Regular G b) (r : Fin n) (hp : Balanced p) (hq : Balanced q)
    (c d : Rat) :
    flows G b r (fun i => c * p i + d * q i) =
      fun e => c * flows G b r p e + d * flows G b r q e := by
  have hz : Balanced (fun _ : Fin n => 0) := sum_zero _
  have hz' : flows G b r (fun _ => 0) = fun _ => 0 := by
    have he : angles G b r (fun _ => 0) = (fun _ => 0) := by
      apply dc_unique h (angles_spec h r hz)
      refine ⟨rfl, ?_⟩
      funext i
      simp [lap, divB, branch, diff, Rat.sub_self, sum_zero]
    funext e
    simp [flows, he, branch, diff, Rat.sub_self]
  have hm := flows_mix h r (balanced_mix hz c hp) d hq
  rw [flows_mix h r hz c hp, hz'] at hm
  unfold mix at hm
  simpa [Rat.zero_add] using hm

theorem slack_shift (h : Regular G b) (r s : Fin n) (hp : Balanced p) :
    angles G b s p = fun i => angles G b r p i - angles G b r p s := by
  apply dc_unique h (angles_spec h s hp)
  refine ⟨Rat.sub_self, ?_⟩
  have he : branch G b (fun i => angles G b r p i - angles G b r p s) =
      branch G b (angles G b r p) := by
    funext e
    unfold branch diff
    grind only
  rw [lap, he]
  exact (angles_spec h r hp).2

theorem slack_invariant (h : Regular G b) (r s : Fin n) (hp : Balanced p) :
    flows G b s p = flows G b r p := by
  unfold flows
  rw [slack_shift h r s hp]
  funext e
  unfold branch diff
  grind only

/-- Column i represents injection at i and withdrawal at slack r. -/
noncomputable def PTDF (G : Graph n m) (b : Vec m) (r : Fin n)
    (e : Fin m) (i : Fin n) := flows G b r (trade i r) e

theorem ptdf_trade (h : Regular G b) (r : Fin n) (e : Fin m) (i j : Fin n) :
    PTDF G b r e i - PTDF G b r e j = flows G b r (trade i j) e := by
  have he : trade i j = mix (trade i r) (-1) (trade j r) := by
    funext t
    unfold trade mix
    grind only
  rw [he, flows_mix h r (balanced_trade _ _) (-1) (balanced_trade _ _)]
  unfold PTDF mix
  grind only

theorem ptdf_slack_invariant (hg : Connected G) (hb : Positive b) (r s : Fin n)
    (e : Fin m) (i j : Fin n) :
    PTDF G b s e i - PTDF G b s e j = PTDF G b r e i - PTDF G b r e j := by
  have h := regular hg hb
  rw [ptdf_trade h, ptdf_trade h, slack_invariant h r s (balanced_trade _ _)]

/-- The line-to-line factor for a transaction along the orientation of k. -/
noncomputable def linePTDF (G : Graph n m) (b : Vec m) (r : Fin n)
    (e k : Fin m) := flows G b r (incidence G k) e

theorem line_ptdf (h : Regular G b) (r : Fin n) (e k : Fin m) :
    linePTDF G b r e k = PTDF G b r e (G.tail k) - PTDF G b r e (G.head k) :=
  (ptdf_trade h r e _ _).symm


/-- Bilinear form of Laplacian symmetry. -/
theorem lap_reciprocity (G : Graph n m) (b : Vec m) (x y : Vec n) :
    dot x (lap G b y) = dot y (lap G b x) := by
  rw [lap, lap, green, green]
  apply sum_congr
  intro e
  unfold branch
  grind only

private theorem transfer_dual (h : Regular G b) (r : Fin n) (hp : Balanced p)
    (e : Fin m) : flows G b r p e = b e * dot (angles G b r (incidence G e)) p := by
  have hu : Balanced (incidence G e) := balanced_trade _ _
  have ht := lap_reciprocity G b (angles G b r p) (angles G b r (incidence G e))
  rw [(angles_spec h r hu).2, (angles_spec h r hp).2, incidence, dot_trade] at ht
  exact congrArg (b e * ·) ht

/-- A row can also be obtained using one solve for the line transaction. -/
theorem ptdf_dual (h : Regular G b) (r : Fin n) (e : Fin m) (i : Fin n) :
    PTDF G b r e i = b e * angles G b r (incidence G e) i := by
  have hu : Balanced (incidence G e) := balanced_trade _ _
  rw [PTDF, transfer_dual h r (balanced_trade _ _), dot_trade, (angles_spec h r hu).1]
  grind only

/-- Multiplying the PTDF matrix by a balanced injection gives the physical flows. -/
theorem ptdf_action (h : Regular G b) (r : Fin n) (hp : Balanced p) (e : Fin m) :
    flows G b r p e = total (fun i => PTDF G b r e i * p i) := by
  rw [transfer_dual h r hp e, dot, ← sum_scale]
  apply sum_congr
  intro i
  rw [ptdf_dual h, Rat.mul_assoc]

/-! ## Rank-one downdate and the diagonal factors -/

private theorem sub_zero (a : Rat) : a - 0 = a := by grind only

/-- Remove one weighted incidence outer product from the Laplacian. -/
theorem lap_outage (G : Graph n m) (b : Vec m) (k : Fin m) (x : Vec n) (i : Fin n) :
    lap G (outage b k) x i =
      lap G b x i - incidence G k i * branch G b x k := by
  let t : Vec m := fun e => incidence G e i * branch G b x e -
    incidence G e i * branch G (outage b k) x e
  have ht (e : Fin m) (he : e ≠ k) : t e = 0 := by
    simp [t, branch, outage, he, Rat.sub_self]
  have hs := sum_single k ht
  change total (fun e => incidence G e i * branch G b x e -
    incidence G e i * branch G (outage b k) x e) = _ at hs
  rw [sum_sub] at hs
  have hk : t k = incidence G k i * branch G b x k := by
    simp [t, branch, outage, sub_zero]
  rw [hk] at hs
  change lap G b x i - lap G (outage b k) x i = _ at hs
  grind only

private theorem inc_bal (G : Graph n m) (k : Fin m) : Balanced (incidence G k) :=
  balanced_trade _ _

private theorem transaction_nonzero (h : Regular G b) (r : Fin n) (k : Fin m) :
    angles G b r (incidence G k) ≠ fun _ => 0 := by
  intro he
  have ht := congrFun (angles_spec h r (inc_bal G k)).2 (G.tail k)
  rw [he] at ht
  simp [lap, divB, branch, diff, Rat.sub_self, sum_zero, incidence, trade, spike,
    G.distinct k, sub_zero] at ht

private theorem transaction_drop_pos (h : Regular G b) (r : Fin n) (k : Fin m) :
    0 < diff G (angles G b r (incidence G k)) k := by
  have hx := angles_spec h r (inc_bal G k)
  have hp := grounded_positive h hx.1 (transaction_nonzero h r k)
  rw [hx.2, incidence, dot_trade] at hp
  exact hp

theorem self_ptdf_positive (hg : Connected G) (hb : Positive b) (r : Fin n) (k : Fin m) :
    0 < linePTDF G b r k k :=
  Rat.mul_pos (hb k) (transaction_drop_pos (regular hg hb) r k)

private theorem outage_energy (h : Regular G b) (r : Fin n) (k : Fin m) :
    let u := angles G b r (incidence G k)
    dot u (lap G (outage b k) u) = (1 - linePTDF G b r k k) * diff G u k := by
  intro u
  have hu : lap G b u = incidence G k := (angles_spec h r (inc_bal G k)).2
  have hd : diff G u k = dot u (incidence G k) := (dot_trade u _ _).symm
  rw [hd]
  unfold dot
  rw [← sum_scale]
  apply sum_congr
  intro i
  rw [lap_outage, hu]
  change u i * (incidence G k i - incidence G k i * linePTDF G b r k k) = _
  grind only

theorem self_ptdf_le_one (hg : Connected G) (hb : Positive b) (r : Fin n) (k : Fin m) :
    linePTDF G b r k k ≤ 1 := by
  have h := regular hg hb
  have hn := lap_nonneg G (outage_nn hb k) (angles G b r (incidence G k))
  rw [outage_energy h r k] at hn
  have hz : 0 ≤ 1 - linePTDF G b r k k :=
    Rat.le_of_mul_le_mul_right (by rw [Rat.zero_mul]; exact hn) (transaction_drop_pos h r k)
  grind only

theorem self_ptdf_lt_one (hg : Connected G) (hb : Positive b) (r : Fin n)
    (hk : ¬ Bridge G k) : linePTDF G b r k k < 1 := by
  have h := regular hg hb
  have hp := grounded_positive (regular_after hb hk) (angles_spec h r (inc_bal G k)).1
    (transaction_nonzero h r k)
  rw [outage_energy h r k] at hp
  have hz := (Rat.mul_pos_iff_of_pos_right (transaction_drop_pos h r k)).mp hp
  grind only

/-- The cut potential is one on the tail component of G minus k. -/
private theorem cut_potential (hg : Connected G) (hk : Bridge G k) :
    ∃ w : Vec n, diff G w k = 1 ∧ ∀ e, e ≠ k → diff G w e = 0 := by
  classical
  let side := Reach G (fun e => e ≠ k) (G.tail k)
  let w : Vec n := fun i => if side i then 1 else 0
  refine ⟨w, ?_, ?_⟩
  · have ht : side (G.tail k) := .refl _
    have hh : ¬ side (G.head k) := (bridge_iff_no_cycle hg).mp hk
    simp [diff, w, ht, hh, sub_zero]
  · intro e he
    have edge : Reach G (fun f => f ≠ k) (G.tail e) (G.head e) := .edge e he
    have same : side (G.tail e) ↔ side (G.head e) :=
      ⟨fun t => .trans t edge, fun t => .trans t (.symm edge)⟩
    simp [diff, w, same, Rat.sub_self]

theorem self_ptdf_of_bridge (hg : Connected G) (hb : Positive b) (r : Fin n)
    (hk : Bridge G k) : linePTDF G b r k k = 1 := by
  obtain ⟨w, hw, h0⟩ := cut_potential hg hk
  let u := angles G b r (incidence G k)
  have hu : lap G b u = incidence G k := (angles_spec (regular hg hb) r (inc_bal G k)).2
  have hf : dot w (lap G b u) = dot (diff G w) (branch G b u) := green G w _
  rw [hu, show dot w (incidence G k) = diff G w k from dot_trade w _ _, hw] at hf
  unfold dot at hf
  rw [sum_single k, hw, Rat.one_mul] at hf
  · exact hf.symm
  · intro e he
    rw [h0 e he, Rat.zero_mul]

theorem self_ptdf_bounds (hg : Connected G) (hb : Positive b) (r : Fin n) (k : Fin m) :
    0 < linePTDF G b r k k ∧ linePTDF G b r k k ≤ 1 :=
  ⟨self_ptdf_positive hg hb r k, self_ptdf_le_one hg hb r k⟩

theorem self_ptdf_eq_one_iff_bridge (hg : Connected G) (hb : Positive b)
    (r : Fin n) (k : Fin m) : linePTDF G b r k k = 1 ↔ Bridge G k := by
  refine ⟨fun he => Classical.byContradiction (fun hk => ?_), self_ptdf_of_bridge hg hb r⟩
  exact (Rat.ne_of_lt (self_ptdf_lt_one hg hb r hk)) he

theorem self_ptdf_strict_iff_cycle (hg : Connected G) (hb : Positive b)
    (r : Fin n) (k : Fin m) : (0 < linePTDF G b r k k ∧ linePTDF G b r k k < 1) ↔
      OnCycle G k := by
  rw [cycle_iff_connected_after hg]
  constructor
  · intro hs
    apply Classical.byContradiction
    intro hk
    exact Rat.ne_of_lt hs.2 (self_ptdf_of_bridge hg hb r hk)
  · intro hc
    exact ⟨self_ptdf_positive hg hb r k, self_ptdf_lt_one hg hb r (fun h => h hc)⟩


/-! ## Single-line outage formula -/

noncomputable def LODF (G : Graph n m) (b : Vec m) (r : Fin n)
    (e k : Fin m) := linePTDF G b r e k / (1 - linePTDF G b r k k)

/-- In the grounded subspace the Sherman–Morrison correction is a
multiple of the pre-outage solution for the k-th line transaction. -/
theorem sherman_morrison (hg : Connected G) (hb : Positive b)
    (hk : ¬ Bridge G k) (r : Fin n) (hp : Balanced p) :
    angles G (outage b k) r p =
      mix (angles G b r p) (flows G b r p k / (1 - linePTDF G b r k k))
        (angles G b r (incidence G k)) := by
  let x := angles G b r p
  let u := angles G b r (incidence G k)
  let f := flows G b r p k
  let d := linePTDF G b r k k
  let c := f / (1 - d)
  have h := regular hg hb
  have hx : DC G b r p x := angles_spec h r hp
  have hu : DC G b r (incidence G k) u := angles_spec h r (inc_bal G k)
  have hd : d < 1 := self_ptdf_lt_one hg hb r hk
  have hn : 1 - d ≠ 0 := by grind only
  have hc : c * (1 - d) = f := Rat.div_mul_cancel hn
  have ho := regular_after hb hk
  apply dc_unique ho (angles_spec ho r hp)
  change DC G (outage b k) r p (mix x c u)
  constructor
  · simp [mix, hx.1, hu.1, Rat.zero_add]
  · funext i
    rw [lap_outage, lap_mix, hx.2, hu.2, branch_mix]
    change p i + c * incidence G k i - incidence G k i * (f + c * d) = p i
    have eq : f + c * d = c := by grind only
    rw [eq]
    grind only

/-- The outaged branch has zero weight and carries no power. -/
theorem outaged_flow_zero (G : Graph n m) (b : Vec m) (k : Fin m)
    (r : Fin n) (p : Vec n) : flows G (outage b k) r p k = 0 := by
  simp [flows, branch, outage]

/-- N−1 line outage distribution formula on every surviving branch.
Here LODF is used only for a surviving branch. -/
theorem lodf_formula (hg : Connected G) (hb : Positive b) (hk : ¬ Bridge G k)
    (r : Fin n) (hp : Balanced p) (e : Fin m) (he : e ≠ k) :
    flows G (outage b k) r p e = flows G b r p e + LODF G b r e k * flows G b r p k := by
  have same (x : Vec n) : branch G (outage b k) x e = branch G b x e := by
    simp [branch, outage, he]
  rw [flows, sherman_morrison hg hb hk r hp, same, branch_mix]
  change flows G b r p e + flows G b r p k / (1 - linePTDF G b r k k) *
    linePTDF G b r e k = _
  unfold LODF
  rw [Rat.div_def, Rat.div_def]
  grind only


/-- Existence and uniqueness with the physical post-outage equations and
the flow update stated together, without assuming any post-outage data. -/
theorem post_power_flow (hg : Connected G) (hb : Positive b) (hk : ¬ Bridge G k)
    (r : Fin n) (hp : Balanced p) :
    ∃ x f, x r = 0 ∧ divB G f = p ∧ f = branch G (outage b k) x ∧ f k = 0 ∧
      (∀ e, e ≠ k → f e = flows G b r p e + LODF G b r e k * flows G b r p k) ∧
      ∀ y g, y r = 0 → divB G g = p → g = branch G (outage b k) y → y = x ∧ g = f := by
  have h := regular_after hb hk
  have hx := angles_spec h r hp
  refine ⟨angles G (outage b k) r p, flows G (outage b k) r p, hx.1, hx.2, rfl,
    outaged_flow_zero G b k r p, lodf_formula hg hb hk r hp, ?_⟩
  rintro y _ yr ye rfl
  have he := dc_unique h (x := y) ⟨yr, ye⟩ hx
  exact ⟨he, congrArg (branch G (outage b k)) he⟩

/-! ## Kernel dependency checks -/

#print axioms balanced_trade
#print axioms balanced_mix
#print axioms cycle_iff_connected_after
#print axioms bridge_iff_no_cycle
#print axioms regular
#print axioms regular_after
#print axioms lap_matrix
#print axioms lap_symmetric
#print axioms green
#print axioms lap_balanced
#print axioms branch_mix
#print axioms lap_mix
#print axioms lap_energy
#print axioms lap_nonneg
#print axioms grounded_positive
#print axioms reduced_symmetric
#print axioms reduced_action
#print axioms reduced_positive
#print axioms dc_exists
#print axioms dc_unique
#print axioms dc_power_flow
#print axioms angles_spec
#print axioms angles_mix
#print axioms flows_mix
#print axioms flows_linear
#print axioms slack_shift
#print axioms slack_invariant
#print axioms ptdf_trade
#print axioms ptdf_slack_invariant
#print axioms line_ptdf
#print axioms lap_reciprocity
#print axioms ptdf_dual
#print axioms ptdf_action
#print axioms lap_outage
#print axioms self_ptdf_positive
#print axioms self_ptdf_le_one
#print axioms self_ptdf_lt_one
#print axioms self_ptdf_of_bridge
#print axioms self_ptdf_bounds
#print axioms self_ptdf_eq_one_iff_bridge
#print axioms self_ptdf_strict_iff_cycle
#print axioms sherman_morrison
#print axioms outaged_flow_zero
#print axioms lodf_formula
#print axioms post_power_flow

end PowerFlowPTDF
