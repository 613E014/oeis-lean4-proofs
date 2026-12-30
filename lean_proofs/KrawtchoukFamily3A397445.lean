import Krawtchouk20R7

/-!
# A397445. Two distinct dyadic blocks

The key issue is preservation of the dyadic difference estimates when
removing powers of two from a row. One division by two consumes two
additional levels of the finite difference table.
-/
namespace Krawtchouk.More
set_option maxHeartbeats 3000000

private theorem halveVariation {f g w : Nat → Int} {n : Nat}
    (v : Slope f g n) (u : Slope g w (n-1))
    (e : g 0 % 2 = 0) (d : w 0 % 2 = 0) :
    Varies (fun j => f j / 2) n 0 := by
  intro a j hj
  obtain ⟨x,hx⟩ := sumEven u e d a j (by omega)
  have eq := tel v j (2^a) hj
  rw [hx] at eq
  rw [Nat.add_zero]
  refine ⟨x, ?_⟩
  dsimp
  omega

/-- Signed Krawtchouk rows in the difference table, extended by zero. -/
private def tower (N i r j : Nat) : Int :=
  if r ≤ i then (-1 : Int)^r * K (N-r) (i-r) j else 0

private theorem tower_step (N i r j : Nat) (hj : j+1 < N+1-r) :
    tower N i r (j+1) - tower N i r j = 2 * tower N i (r+1) j := by
  unfold tower
  by_cases h : r < i
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
        ← Int.mul_sub, show N-r=N-(r+1)+1 by omega, show i-r=i-(r+1)+1 by omega,
        kStep _ _ _ (by omega), Int.pow_succ]
    grind
  · rw [ite_eq_right (show ¬ r+1 ≤ i by omega)]
    by_cases he : r = i
    · subst r
      have c (l : List Int) : coeff l 1 = 1 := by
        induction l with
        | nil => rfl
        | cons a l ih => rw [coeff,c0]; simp [ih]
      simp [K, c]
    · simp [show ¬r ≤ i by omega]

private theorem tower_var (N i r : Nat) (hr : r ≤ N) :
    Varies (tower N i r) (N+1-r) 0 := by
  intro a j hj
  unfold tower
  split
  · rw [← Int.mul_sub]
    exact Int.dvd_mul_of_dvd_right (kVar (N-r) (i-r) a j (by omega))
  · simp

private def Reduced (N i p r : Nat) (f : Nat → Int) : Prop :=
  Varies f (N+1-r) 0 ∧ ∀ j, j < N+1-r → tower N i r j = 2^p * f j

private theorem reduced_slope {N i p r : Nat} {f g : Nat → Int}
    (a : Reduced N i p r f) (b : Reduced N i p (r+1) g) :
    Slope f g (N+1-r) := by
  constructor
  · rw [show N+1-r-1=N+1-(r+1) by omega]
    exact b.1
  · intro j hj
    have v := tower_step N i r j hj
    rw [a.2 _ hj, a.2 _ (by omega), b.2 _ (by omega), ← Int.mul_sub, Int.mul_left_comm 2] at v
    exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.pow_pos (by decide))) v

private theorem reduce_row (N i p r : Nat) (bound : r+2*p ≤ N)
    (ev : ∀ k, r ≤ k → k ≤ r+2*p → (2 : Int)^p ∣ tower N i k 0) :
    ∃ f, Reduced N i p r f := by
  induction p generalizing r with
  | zero =>
    exact ⟨tower N i r, tower_var N i r (by omega), fun _ _ => by simp⟩
  | succ p ih =>
    have lower (s : Nat) (lo : r ≤ s) (hi : s ≤ r+2) : ∃ f, Reduced N i p s f := by
      apply ih s (by omega)
      intro k hk lk
      obtain ⟨x, hx⟩ := ev k (by omega) (by omega)
      exact ⟨2*x, by rw [hx, Int.pow_succ, Int.mul_assoc]⟩
    obtain ⟨f,hf⟩ := lower r (by omega) (by omega)
    obtain ⟨g,hg⟩ := lower (r+1) (by omega) (by omega)
    obtain ⟨w,hw⟩ := lower (r+2) (by omega) (by omega)
    have even {s : Nat} {u : Nat → Int} (h : Reduced N i p s u)
        (lo : r ≤ s) (hi : s ≤ r+2) : u 0 % 2 = 0 := by
      obtain ⟨x,hx⟩ := ev s lo (by omega)
      rw [h.2 0 (by omega), Int.pow_succ, Int.mul_assoc] at hx
      have := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.pow_pos (by decide))) hx
      omega
    have sw := reduced_slope hg hw
    rw [show N+1-(r+1)=N+1-r-1 by omega] at sw
    refine ⟨fun j => f j / 2, halveVariation (reduced_slope hf hg) sw
      (even hg (by omega) (by omega)) (even hw (by omega) (by omega)), ?_⟩
    intro j hj
    have e := (parity hf.1 j hj).trans (even hf (by omega) (by omega))
    rw [hf.2 j hj, Int.pow_succ, Int.mul_assoc, show 2 * (f j / 2) = f j by omega]


private theorem drop_odd {x y : Int} {p : Nat} (o : x % 2 = 1)
    (d : (2:Int)^p ∣ x*y) : (2:Int)^p ∣ y := by
  induction p generalizing y with
  | zero => simp
  | succ p ih =>
    obtain ⟨z,hz⟩ := d
    rw [Int.pow_succ, Int.mul_right_comm] at hz
    have r := congrArg (fun t : Int => t % 2) hz
    rw [Int.mul_emod, o] at r
    have e : y = y/2*2 := by omega
    have a : x*(y/2) = 2^p*z := by
      apply Int.eq_of_mul_eq_mul_right (by decide : (2:Int) ≠ 0)
      rw [Int.mul_assoc, ← e, hz]
    obtain ⟨w,hw⟩ := ih (y := y/2) ⟨z,a⟩
    exact ⟨w,by rw [Int.pow_succ, Int.mul_right_comm, ← hw, ← e]⟩

private theorem tower_div {N i p k : Nat} (hi : i ≤ N)
    (v : Exact (binom N i : Int) p) (o : binom N k % 2 = 1) :
    (2:Int)^p ∣ tower N i k 0 := by
  unfold tower
  split
  next hk =>
    rw [zeroK]
    apply Int.dvd_mul_of_dvd_right
    apply drop_odd (x := binom N k) (by omega)
    have h := tripleBin N i k k hi (by omega) hk (by omega)
    rw [Nat.sub_self, show binom k k=1 by rw [asChoose,SRSTriangle.choose_self],
        Nat.mul_one, show binom (N-i) 0=1 by rw [binom], Nat.mul_one] at h
    obtain ⟨z,hz⟩ := v
    rw [← Int.natCast_mul, h, Int.natCast_mul, hz]
    exact ⟨(2*z+1)*(binom i k : Int), Int.mul_assoc ..⟩
  next => simp

private theorem tower_one {N i : Nat} (hi : i ≤ N) :
    (N:Int)*tower N i 1 0 = -(i:Int)*tower N i 0 0 := by
  by_cases e : i=0
  · simp [tower,e]
  have h := (bn N i hi).resolve_right e
  have a := congrArg Int.ofNat h
  simp only [Int.ofNat_eq_natCast, Int.natCast_mul] at a
  simp [tower, show 1≤i by omega, zeroK]
  grind

/-- A local normalization criterion. Only the first 2p+2 binomial
coefficients have to be odd to remove the exact power 2^p from row i. -/
theorem normalized_row {N i p : Nat} (hi : i ≤ N) (bound : 2*p+1 ≤ N)
    (v : Exact (binom N i : Int) p)
    (o : ∀ k, k ≤ 2*p+1 → binom N k % 2 = 1) :
    ∃ f, Nice (N+1) f i ∧ ∀ j, j ≤ N → K N i j = 2^p * f j := by
  obtain ⟨f,hf⟩ := reduce_row N i p 0 (by omega)
    (fun k _ hk => tower_div hi v (o k (by omega)))
  obtain ⟨g,hg⟩ := reduce_row N i p 1 (by omega)
    (fun k _ hk => tower_div hi v (o k (by omega)))
  have recover (j : Nat) (hj : j ≤ N) : K N i j = 2^p * f j := by
    simpa [tower] using hf.2 j (by omega)
  have odd : f 0 % 2 = 1 := by
    obtain ⟨z,hz⟩ := v
    have h := recover 0 (by omega)
    rw [zeroK, hz] at h
    have := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.pow_pos (by decide))) h
    omega
  refine ⟨f, ⟨g, reduced_slope hf hg, odd, ?_⟩, recover⟩
  have on := o 1 (by omega)
  rw [bOne] at on
  have h := tower_one hi
  rw [hg.2 0 (by omega), hf.2 0 (by omega), Int.mul_left_comm, Int.mul_left_comm (-(i:Int))] at h
  have e := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.pow_pos (by decide))) h
  have u := congrArg (fun x : Int => x%2) e
  rw [Int.mul_emod, Int.mul_emod (-(i:Int)), odd, show (N:Int)%2=1 by omega] at u
  omega


/-! ## Valuations in doubled Pascal rows -/
open SRSTriangle (fact fact_pos)

private theorem double_fact (n : Nat) :
    ∃ u : Nat, u%2=1 ∧ fact (2*n) = 2^n * fact n * u := by
  induction n with
  | zero => exact ⟨1,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih
    refine ⟨(2*n+1)*u, ?_, ?_⟩
    · rw [Nat.mul_mod,hu]; omega
    · rw [show 2*(n+1)=2*n+1+1 by omega, fact, fact, he, fact, Nat.pow_succ]
      grind

private theorem split_fact (m : Nat) :
    ∃ u : Nat, u%2=1 ∧ fact m = 2^(m/2) * fact (m/2) * u := by
  obtain ⟨u,hu,he⟩ := double_fact (m/2)
  by_cases h : m = 2*(m/2)
  · exact ⟨u,hu,by rw [← he,← h]⟩
  · refine ⟨m*u,by rw [Nat.mul_mod,hu];omega,?_⟩
    have e : fact m = m * fact (2*(m/2)) := by
      conv => lhs; rw [show m=2*(m/2)+1 by omega,fact]
      rw [show 2*(m/2)+1=m by omega]
    rw [e,he]; ac_rfl

private theorem lift_val {m n i p : Nat} (hi : i ≤ m)
    (hm : m/2=n) (hd : (m-i)/2=n-i/2)
    (v : Exact (binom n (i/2) : Int) p) : Exact (binom m i : Int) p := by
  obtain ⟨u,ou,eu⟩ := split_fact m
  obtain ⟨s,os,es⟩ := split_fact i
  obtain ⟨t,ot,et⟩ := split_fact (m-i)
  rw [hm] at eu
  rw [hd] at et
  have h := bf m i hi
  rw [eu,es,et,← bf n (i/2) (by omega)] at h
  let z := 2^n * (fact (i/2) * fact (n-i/2))
  have q : (s*t) * binom m i = u * binom n (i/2) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < z from
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (fact_pos _) (fact_pos _)))
    unfold z
    calc
      _ = binom m i * (2^(i/2) * fact (i/2) * s * (2^(n-i/2) * fact (n-i/2) * t)) := by
        have e : 2^n = 2^(i/2)*2^(n-i/2) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        rw [e]; ac_rfl
      _ = _ := h.trans (by ac_rfl)
  have ost : s*t%2=1 := by rw [Nat.mul_mod, os, ot]
  exact transfer (s*t : Nat) u _ _ (by omega) (by omega)
    (by rw [← Int.natCast_mul, ← Int.natCast_mul,q]) p v

private theorem binom_lift {m b h i q p : Nat} (e : b=2^h) (lo : q*b ≤ i)
    (hi : i < (q+1)*b) (lt : q < m)
    (v : Exact (binom (m-1) q : Int) p) : Exact (binom (m*b-1) i : Int) p := by
  subst b
  induction h generalizing i with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at lo hi ⊢
    rwa [show i=q by omega]
  | succ h ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at lo hi ⊢
    have z := Nat.pow_pos (a:=2) (n:=h) (by decide)
    have l : (q+1)*2^h ≤ m*2^h := Nat.mul_le_mul_right (2^h) lt
    have mp := Nat.mul_pos (by omega : 0 < m) z
    rw [show m*2^h*2-1 = 2*(m*2^h-1)+1 by omega]
    exact lift_val (by omega) (by omega) (by omega) (ih (i:=i/2) (by omega) (by omega))

private theorem odd_prefix {m b h : Nat} (e : b = 2^h) (pos : 0 < m)
    (k : Nat) (lt : k < b) : binom (m*b-1) k % 2 = 1 := by
  obtain ⟨z,hz⟩ := binom_lift (m:=m) (q:=0) (p:=0) e (by simp) (by simpa using lt)
    pos (by rw [binom];exact ⟨0,rfl⟩)
  rw [Int.pow_zero,Int.one_mul] at hz
  omega


/-- The dyadic valuation of the q-th entry in Pascal row 2^a. -/
private def level : Nat → Nat → Nat
  | 0, _ => 0
  | a+1, q => if q%2=0 then level a (q/2) else a+1

private theorem level_le (a q : Nat) : level a q ≤ a := by
  induction a generalizing q with
  | zero => exact Nat.le_refl _
  | succ a ih =>
    rw [level]
    split
    · exact Nat.le.step (ih _)
    · exact Nat.le_refl _

private theorem level_val (a q : Nat) (hq : q ≤ 2^a) :
    Exact (binom (2^a) q : Int) (level a q) := by
  induction a generalizing q with
  | zero =>
    have : q=0 ∨ q=1 := by omega
    rcases this with rfl|rfl <;> exact ⟨0,rfl⟩
  | succ a ih =>
    rw [level]
    split
    next he =>
      rw [Nat.pow_succ] at hq ⊢
      exact lift_val hq (by omega) (by omega) (ih (q/2) (by omega))
    next ho =>
      have h := (bn (2^(a+1)) q hq).resolve_right (by omega)
      have o := binOdd (a+1) (q-1) (by omega)
      apply transfer (q:Int) (binom (2^(a+1)-1) (q-1)) _ ((2:Int)^(a+1))
        (by omega) (by omega)
      · rw [Int.mul_comm,← Int.natCast_mul,←h, Int.natCast_mul, Int.natCast_pow,
          Int.mul_comm]
        rfl
      · exact ⟨0, by simp⟩

private theorem row_val {a b h i : Nat} (e : b=2^h) (hi : i < (2^a+1)*b) :
    Exact (binom ((2^a+1)*b-1) i : Int) (level a (i/b)) := by
  have pos : 0 < b := by rw [e]; exact Nat.pow_pos (by decide)
  have lt : i/b < 2^a+1 := (Nat.div_lt_iff_lt_mul pos).2 hi
  refine binom_lift e (Nat.div_mul_le_self i b) ?_ lt ?_
  · exact (Nat.div_lt_iff_lt_mul pos).1 (Nat.lt_succ_self _)
  · rw [Nat.add_sub_cancel]; exact level_val a _ (by omega)

private theorem level_sum (a : Nat) :
    ((List.range (2^a+1)).map (level a)).sum + 2^a = a*2^a + 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have aux (n : Nat) :
        ((List.range (2*n+1)).map (level (a+1))).sum =
        ((List.range (n+1)).map (level a)).sum + (a+1)*n := by
      induction n with
      | zero => simp [List.range_succ,level]
      | succ n hn =>
        rw [show 2*(n+1)+1=2*n+1+1+1 by omega, List.range_succ,
          List.range_succ]
        conv => rhs; rw [List.range_succ]
        simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,hn]
        rw [show level (a+1) (2*n+1)=a+1 by rw [level,ite_eq_right (by omega)],
            show level (a+1) (2*n+1+1)=level a (n+1) by
              rw [level,ite_eq_left (by omega),show (2*n+1+1)/2=n+1 by omega],
            Nat.mul_succ]
        omega
    rw [Nat.pow_succ',aux]
    grind

private theorem row_matrix {n : Nat} (p : Nat → Nat)
    (h : ∀ i, i < n → ∃ f, Nice n f i ∧ ∀ j, j < n → K (n-1) i j = 2^(p i)*f j) :
    ∃ M : Mat, (∀ i, Nice n (M i) i) ∧
      perm n (K (n-1)) = 2^((List.range n).map p).sum * perm n M := by
  have allRows (i : Nat) : ∃ f, Nice n f i ∧
      (i < n → ∀ j, j < n → K (n-1) i j = 2^(p i)*f j) := by
    by_cases hi : i < n
    · obtain ⟨f,a,c⟩ := h i hi
      exact ⟨f,a,fun _ => c⟩
    · refine ⟨fun j => 1+2*(i:Int)*j, ⟨fun _ => i, ⟨?_,?_⟩,by simp,rfl⟩,fun u => (hi u).elim⟩
      · intro a j _; simp
      · intro j _; simp; grind
  let M : Mat := fun i => Classical.choose (allRows i)
  have spec (i : Nat) := Classical.choose_spec (allRows i)
  refine ⟨M,fun i => (spec i).1,?_⟩
  have prod (l : List Nat) :
      (l.map (fun i => (2:Int)^(p i))).prod = 2^(l.map p).sum := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih, Int.pow_add]
  have nd : (List.range n).Nodup := List.nodup_range
  unfold perm
  rw [transposed (K _) _ _ nd nd rfl, transposed M _ _ nd nd rfl, ← prod, ← scaleCol]
  apply congrP
  intro i hi j hj
  exact (spec j).2 (List.mem_range.mp hj) i (List.mem_range.mp hi)


/-! ## Joining two disjoint binary digits -/

/-- The last part of Round 6's genBlock, with its moment hypothesis
exposed so that the exceptional row tests at n=20 suffice too. -/
private theorem block_by_moment {M : Mat} {h b t : Nat} (e : b=2^h) (lb : 4≤b)
    (mom : ∀ l, ∃ z : Int, moment M (cols b t) l = 2^h*(1+(l.sum:Int)+2*z)) :
 ∃ f, J M (cols b t)=sm (2^(b-1)) f ∧ near f (W b) := by
 let c := cols b t
 have sz : c.length=b := by simp [c,cols]
 have point (l : List Nat) :
     ∃ z : Int, J M c l=2^(b-1)*(W b l+2*z) := by
  by_cases k : l.length=b
  · have good (r : List Nat) : (2:Int)^h ∣ moment M c r := by
     obtain ⟨x,u⟩ := mom r
     exact ⟨_,u⟩
    obtain ⟨y,hy⟩ := leading M c h good l (by intro hl;rw [hl] at k;simp at k;omega) (by omega)
    obtain ⟨x,hx⟩ := mom l
    change moment M c l=_ at hx
    obtain ⟨a,ha,pa⟩ := facAux h (b-1) (by omega)
    have o := pa.mp (by omega)
    have oz : a=2*(a/2)+1 := by omega
    have ep : (2:Int)^b=2^(b-1)*2 := by
     conv => lhs;rw [show b=b-1+1 by omega,Int.pow_succ]
    rw [←same _ _ _ (by omega),k,hx,ep,←Int.mul_assoc,Int.mul_comm (sf _),ha] at hy
    rw [model _ (by omega),ite_eq_left k]
    exact ⟨y+a*x+a/2*(1+(l.sum:Int)),by grind⟩
  · exact ⟨0,by rw [degree _ _ _ (by omega),model _ (by omega),ite_eq_right k];simp⟩
 let f : FunL := fun l => J M c l / 2^(b-1)
 have hp : 0<(2:Int)^(b-1) := Int.pow_pos (by decide)
 have fp (l) : ∃ z : Int, f l=W b l+2*z := by
  obtain ⟨z,hz⟩ := point l
  exact ⟨z,by unfold f;rw [hz,Int.mul_ediv_cancel_left _ (Int.ne_of_gt hp)]⟩
 refine ⟨f,?_,nearOf _ _ fp⟩
 funext l
 obtain ⟨z,hz⟩ := point l
 change J M c l=2^(b-1)*(J M c l/2^(b-1))
 rw [hz,Int.mul_ediv_cancel_left _ (Int.ne_of_gt hp)]

private theorem columns_split (b c : Nat) :
    List.range (b+c) = cols b 0 ++ cols c b := by
  have h : cols b 0 = List.range b := by simp [cols]
  rw [h]
  unfold cols
  induction c with
  | zero => simp
  | succ c ih => rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ]; simp

private theorem even_range (n : Nat) (hn : n%4=0) : (List.range n).sum%2=0 := by
  have aux (m : Nat) : (List.range (4*m)).sum%2=0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 4*(m+1)=4*m+1+1+1+1 by omega, List.range_succ, List.range_succ,
          List.range_succ,List.range_succ]
      simp only [List.sum_append,List.sum_singleton]
      omega
  rw [show n=4*(n/4) by omega]
  exact aux _

private theorem two_blocks {M : Mat} {b c : Nat}
    (hb : 4 ≤ b) (hc : 4 ≤ c) (ev : (b+c)%4=0) (od : binom (b+c) b % 2 = 1)
    (u : ∃ f, J M (cols b 0)=sm (2^(b-1)) f ∧ near f (W b))
    (v : ∃ g, J M (cols c b)=sm (2^(c-1)) g ∧ near g (W c)) :
    Exact (perm (b+c) M) (b+c-2) := by
  obtain ⟨f,hf,af⟩ := u
  obtain ⟨g,hg,ag⟩ := v
  obtain ⟨z,hz⟩ := joined (by omega) (by omega) od af ag
  let l := List.range (b+c)
  have even : l.sum%2=0 := even_range _ ev
  have odd : (f ⊛ g) l = 2*((l.sum:Int)/2 + z l)+1 := by
    rw [hz]
    simp only [add,sm,model (b+c) (by omega),show l.length=b+c from List.length_range,ite_true]
    omega
  refine ⟨(l.sum:Int)/2 + z l,?_⟩
  unfold perm
  rw [← permJ _ _ _ List.nodup_range rfl]
  conv => lhs; arg 2; rw [columns_split]
  rw [concat,hf,hg,smL,smR]
  change (2:Int)^(b-1)*(2^(c-1)*(f ⊛ g) l) = _
  rw [odd,← Int.mul_assoc,← Int.pow_add,show b-1+(c-1)=b+c-2 by omega]

private theorem join_odd (a h : Nat) (ha : 1 ≤ a) :
    binom (2^h+2^a*2^h) (2^h) % 2 = 1 := by
  induction h with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one,bOne]
    cases a with
    | zero => omega
    | succ a => rw [Nat.pow_succ]; omega
  | succ h ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,←Nat.add_mul,Nat.mul_comm _ 2,Nat.mul_comm (2^h) 2]
    exact (binPair _ _).1.trans ih

private theorem normalized_two {a h b : Nat} (ha : 1 ≤ a) (e : b=2^h) (hb : 4 ≤ b)
    (M : Mat) (nice : ∀ i, Nice ((2^a+1)*b) (M i) i) :
    Exact (perm ((2^a+1)*b) M) ((2^a+1)*b-2) := by
  rw [Nat.add_mul,Nat.one_mul,Nat.add_comm] at nice ⊢
  have hc : 4 ≤ 2^a*b := Nat.le_trans hb (Nat.le_mul_of_pos_left b (Nat.pow_pos (by decide)))
  have e' : 2^a*b=2^(a+h) := by rw [e,Nat.pow_add]
  have o := join_odd a h ha
  rw [← e] at o
  have ev : b%4=0 := by
    cases h with
    | zero => simp at e; omega
    | succ h =>
      cases h with
      | zero => simp at e; omega
      | succ h => rw [Nat.pow_succ,Nat.pow_succ] at e; omega
  exact two_blocks hb hc (by rw [Nat.add_mod,Nat.mul_mod,ev]; simp) o
    (genBlock nice h b 0 e hb (by omega)) (genBlock nice (a+h) (2^a*b) b e' hc (by omega))


private theorem repeated_sum (p : Nat → Nat) (b m : Nat) (hb : 0 < b) :
    ((List.range (m*b)).map (fun i => p (i/b))).sum =
      ((List.range m).map p).sum * b := by
  induction m with
  | zero => simp
  | succ m ih =>
    have app (t q : Nat) : List.range (t+q) = List.range t ++ cols q t := by
      rw [columns_split,show cols t 0=List.range t by simp [cols]]
    have block (q : Nat) (hq : q ≤ b) :
        ((cols q (m*b)).map (fun i => p (i/b))).sum = p m*q := by
      unfold cols
      induction q with
      | zero => simp
      | succ q iq =>
        have e : (m*b+q)/b=m := by
          have l := (Nat.le_div_iff_mul_le hb).2 (Nat.le_add_right (m*b) q)
          have u : (m*b+q)/b < m+1 :=
            (Nat.div_lt_iff_lt_mul hb).2 (by rw [Nat.succ_mul];omega)
          omega
        rw [List.range_succ,List.map_append,List.map_append,List.sum_append,iq (by omega)]
        simp [e,Nat.mul_succ]
    rw [Nat.succ_mul,app,List.map_append,List.sum_append,ih,block b (by omega)]
    conv => rhs; rw [List.range_succ]
    simp [Nat.add_mul]

/-- For two set bits in the dimension, sufficiently many low zero bits
give the full valuation, including the powers removed from the rows. -/
theorem two_digit_valuation (a h : Nat) (ha : 1 ≤ a) (gap : 2*a+2 ≤ 2^h) :
    Exact (perm ((2^a+1)*2^h) (K ((2^a+1)*2^h-1))) ((a*2^a+2)*2^h-2) := by
  let b := 2^h
  let n := (2^a+1)*b
  have hb : 4 ≤ b := by unfold b; omega
  have bn' : b ≤ n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  let p := fun i => level a (i/b)
  have hi (i : Nat) (lt : i < n) : ∃ f, Nice n f i ∧ ∀ j, j < n → K (n-1) i j = 2^(p i)*f j := by
    have hp : 2*p i + 1 < b := by
      have hl : p i ≤ a := level_le _ _
      unfold b at *
      omega
    obtain ⟨f,hf,e⟩ := normalized_row (N:=n-1) (i:=i) (p:=p i) (by omega)
      (by omega) (row_val (a:=a) (h:=h) (b:=b) rfl lt)
      (fun k hk => odd_prefix (m:=2^a+1) (h:=h) (b:=b) rfl (Nat.succ_pos _) k (by omega))
    rw [Nat.sub_add_cancel (by omega)] at hf
    exact ⟨f,hf,fun j hj => e j (by omega)⟩
  obtain ⟨M,nice,recover⟩ := row_matrix p hi
  obtain ⟨x,hx⟩ := normalized_two (a:=a) (h:=h) ha rfl hb M nice
  have eq : ((List.range n).map p).sum + (n-2) = (a*2^a+2)*b-2 := by
    unfold p n
    rw [repeated_sum _ _ _ (by omega)]
    have l := congrArg (fun x => x*b) (level_sum a)
    simp only [Nat.add_mul,Nat.one_mul] at l ⊢
    omega
  refine ⟨x,?_⟩
  change perm n (K (n-1)) = 2^((a*2^a+2)*b-2)*(2*x+1)
  rw [recover,hx,←Int.mul_assoc,←Int.pow_add,eq]

theorem valuation20 : Exact (perm 20 (K 19)) 38 := by
  obtain ⟨M,eq,u,v⟩ := twentyBlocks
  obtain ⟨x,hx⟩ := two_blocks (by decide : 4 ≤ 4) (by decide : 4 ≤ 16)
    (by decide) (by decide +kernel)
    (block_by_moment (h:=2) rfl (by decide) u)
    (block_by_moment (h:=4) rfl (by decide) v)
  change perm 20 M = 2^18*(2*x+1) at hx
  exact ⟨x,by rw [eq,hx,← Int.mul_assoc,← Int.pow_add]⟩

end Krawtchouk.More

namespace Krawtchouk

private theorem from_exact {x : Int} {k : Nat} (v : Exact x k) : x ≠ 0 := by
  obtain ⟨z,hz⟩ := v
  rw [hz]
  exact Int.mul_ne_zero (Int.ne_of_gt (Int.pow_pos (by decide))) (by omega)

theorem twoDigitNonzero (a h : Nat) (ha : 1 ≤ a) (gap : 2*a+2 ≤ 2^h) :
    perm ((2^a+1)*2^h) (K ((2^a+1)*2^h-1)) ≠ 0 :=
  from_exact (More.two_digit_valuation a h ha gap)

/-- The third infinite family. The small case h=2 uses its own block test. -/
theorem fivePowerValuation (h : Nat) (hh : 2 ≤ h) :
    Exact (perm (5*2^h) (K (5*2^h-1))) (10*2^h-2) := by
  by_cases e : h=2
  · subst h; exact More.valuation20
  · have l : 8 ≤ 2^h := Nat.pow_le_pow_right (n:=2) (i:=3) (by decide) (by omega)
    exact More.two_digit_valuation 2 h (by decide) (by omega)

theorem fivePowerNonzero (h : Nat) (hh : 2 ≤ h) :
    perm (5*2^h) (K (5*2^h-1)) ≠ 0 :=
  from_exact (fivePowerValuation h hh)

end Krawtchouk

#print axioms Krawtchouk.More.normalized_row
#print axioms Krawtchouk.More.two_digit_valuation
#print axioms Krawtchouk.More.valuation20
#print axioms Krawtchouk.twoDigitNonzero
#print axioms Krawtchouk.fivePowerValuation
#print axioms Krawtchouk.fivePowerNonzero
