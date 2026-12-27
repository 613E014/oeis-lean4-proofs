import SRSTriangleA384704
namespace SRSTriangle
set_option maxHeartbeats 1500000

def Lost (s : Nat) : List Nat → Prop
| [] => False
| [_] => False
| x::y::t => (2*x ≤ y ∧ y < s*x) ∨ Lost s (y::t)

theorem compareGaps (s : Nat) (hs : 2 ≤ s) (l : List Nat) :
 countShiftGaps 2 l < l.length + (if l=[] then 1 else 0) ∧
 countShiftGaps s l ≤ countShiftGaps 2 l ∧
 (countShiftGaps s l < countShiftGaps 2 l ↔ Lost s l) := by
 induction l with
 | nil => simp [countShiftGaps,Lost]
 | cons x l ih =>
  cases l with
  | nil => simp [countShiftGaps,Lost]
  | cons y t =>
   simp only [List.length_cons,List.cons_ne_nil,ite_false] at ih ⊢
   rw [countShiftGaps,countShiftGaps,Lost]
   have := Nat.mul_le_mul_right x hs
   rw [← ih.2.2]; split <;> split <;> omega

theorem obstruction {i j k : Nat} (h : IsMinT i j k) (even : k%2=0) :
 j < srsParts (oddPart k) ∧ srsParts (oddPart k) ≤ i ∧
 Lost (2^(v2 k+1)) (divisors (oddPart k)) := by
 obtain ⟨hk,ht,hj,least⟩ := h
 obtain ⟨eq,odd⟩ := oddPart_spec k hk
 let m := oddPart k
 have hm : 1 ≤ m := by unfold m; omega
 have lt : m < k := by
  have u : m ∣ k := ⟨2^v2 k,by rw [Nat.mul_comm]; exact eq.symm⟩
  have := Nat.le_of_dvd hk u
  unfold m at *; omega
 have ne : srsParts m ≠ j := by
  intro e
  have ht' : oddDivCount m=i := by rw [oddDivCount,oddPart_of_odd hm odd]; exact ht
  exact Nat.not_le_of_lt lt (least m hm ht' e)
 have one : srsParts m=1+countShiftGaps 2 (divisors m) := by
  simpa using srs_miracle_formula 0 m odd hm
 have two := srs_miracle_formula (v2 k) (oddPart k) odd hm
 rw [eq,hj] at two
 have big : 2 ≤ 2^(v2 k+1) := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) (by omega)
 have nz : divisors m ≠ [] := by
  have : m ∈ divisors m := (mem_divisors_iff hm).mpr ⟨hm,Nat.dvd_refl _⟩
  intro no; rw [no] at this; contradiction
 obtain ⟨bound,mono,iff'⟩ := compareGaps _ big (divisors m)
 simp only [nz,ite_false] at bound
 change (divisors m).length=i at ht
 unfold m at *
 exact ⟨by omega,by omega,iff'.mp (by omega)⟩

theorem diagonal {i k : Nat} (h : IsMinT i i k) : k%2=1 := by
 by_cases e : k%2=0
 · have := obstruction h e; omega
 · omega

theorem primePowerShape {m i : Nat} (hm : 1≤m) (hi : IsPrime i)
 (ht : (divisors m).length=i) : ∃ p a, IsPrime p ∧ m=p^a := by
 have hm2 : 2≤m := by
  by_cases e : m=1
  · subst m; have := hi.1; simp [divisors] at ht; omega
  · omega
 obtain ⟨p,hp,d⟩ := exists_prime_dvd hm2
 obtain ⟨a,u,eq,nu,hu⟩ := extract_prime_power hm hp
 have ha : a≠0 := by intro e; rw [e,Nat.pow_zero,Nat.one_mul] at eq; exact nu (eq ▸ d)
 have cop : Nat.Coprime p u := by
  unfold Nat.Coprime
  rcases hp.2 _ (Nat.gcd_dvd_left p u) with t|t
  · exact t
  · exact absurd (t ▸ Nat.gcd_dvd_right p u) nu
 have l := divisors_coprime_length (Nat.one_le_pow a p (by have := hp.1; omega)) hu (cop.pow_left a)
 rw [←eq,ht,divisors_prime_pow_length p a hp] at l
 have e := hi.2 (a+1) ⟨_,l⟩
 have len : (divisors u).length=1 := by
  have same : a+1=i := by omega
  rw [same] at l
  exact Nat.eq_of_mul_eq_mul_left (by have := hi.1; omega) (l.symm.trans (Nat.mul_one i).symm)
 have sub : [1,u] ⊆ divisors u := by
  intro x hx; simp at hx; rw [mem_divisors_iff hu]; rcases hx with rfl|rfl <;> simp [hu]
 have eu : u=1 := by
  apply Classical.byContradiction; intro h
  have := (show [1,u].Nodup by simp [Ne.symm h]).length_le_of_subset sub
  simp [len] at this
 exact ⟨p,a,hp,by simpa [eu] using eq⟩




theorem powerCase {i j k p a : Nat} (h : IsMinT i j k) (hj : 2≤j)
 (hp : IsPrime p) (eq : oddPart k=p^a) : j=i ∧ k%2=1 := by
 obtain ⟨e,odd⟩ := oddPart_spec k h.1
 have hm : 1≤oddPart k := by omega
 have g := srs_miracle_formula (v2 k) (oddPart k) odd hm
 have pp := hp.1
 have dl : divisors (oddPart k)=(List.range (a+1)).map (fun b => p^b) := by
  apply list_eq_of_strictly_sorted_iff (divisors_strictly_sorted _)
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun {x y} hxy => Nat.pow_lt_pow_right pp hxy)
  · intro d; rw [mem_divisors_iff hm,List.mem_map,eq]
    constructor
    · rintro ⟨pos,div⟩
      obtain ⟨b,hb,rfl⟩ := (divisors_prime_pow_mem hp pos).mp div
      exact ⟨b,List.mem_range.mpr (by omega),rfl⟩
    · rintro ⟨b,hb,rfl⟩; rw [List.mem_range] at hb
      have pos := Nat.one_le_pow b p (by omega)
      exact ⟨pos,(divisors_prime_pow_mem hp pos).mpr ⟨b,by omega,rfl⟩⟩
 rw [e,h.2.2.1,dl,countShiftGaps_geom _ p a (by omega)] at g
 have ht := h.2.1
 rw [oddDivCount,eq,divisors_prime_pow_length p a hp] at ht
 have ji : j=i := by split at g <;> omega
 exact ⟨ji,diagonal (show IsMinT i i k from ji ▸ h)⟩

theorem primeCase {i j k : Nat} (hi : IsPrime i) (h : IsMinT i j k) (hj : 2≤j) :
 j=i ∧ k%2=1 := by
 have := (oddPart_spec k h.1).2
 obtain ⟨p,a,hp,eq⟩ := primePowerShape (m:=oddPart k) (by omega) hi h.2.1
 exact powerCase h hj hp eq

theorem third {i k : Nat} (hi : 3≤i) (h : IsMinT i 3 k) : k%2=1 := by
 by_cases h3 : i=3
 · subst i; exact diagonal h
 by_cases h8 : i=8
 · subst i; rw [minT_unique h minT_8_3]
 by_cases pr : IsPrime i
 · exact (primeCase pr h (by decide)).2
 obtain ⟨m,hm⟩ := exists_minOddWithDivCount i (by omega)
 rw [minT_unique h (conj5_A384704_full i m (by omega) pr h8 hm)]
 exact hm.2.1


-- Retain the actual cut and the two tests from the Round 4 interleaving proof.
set_option linter.all false
theorem twoChains (p q i S : Nat)
    (hp : IsPrime p) (hq : IsPrime q) (hpq : p ≠ q) (hi : 2 ≤ i) (_hS : 2 ≤ S) :
    let g := countShiftGaps S (divisors (p^(i-1)*q))
    (p^(i-1)<q ∧ g=(if S≤p then i-1 else 0)+(if S*p^(i-1)≤q then 1 else 0)+(if S≤p then i-1 else 0)) ∨
    ∃ a, a≤i-2 ∧ p^a<q ∧ q<p^(a+1) ∧ g=
      (if S≤p then a else 0)+(if S*p^a≤q then i-a else 0)+
      (if S*q≤p^(a+1) then i-a-1 else 0)+(if S≤p then a else 0) := by
  have hp2 : 2 ≤ p := hp.1
  have hq2 : 2 ≤ q := hq.1
  have hm1 : 1 ≤ p ^ (i - 1) * q := Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (by omega)
  -- Characterize divisors of p^(i-1) * q: exact set `{p^r | r ≤ i-1} ∪ {p^r * q | r ≤ i-1}`!
  have hmem : ∀ d, d ∈ divisors (p ^ (i - 1) * q) ↔
      (∃ r, r ≤ i - 1 ∧ d = p ^ r) ∨ (∃ r, r ≤ i - 1 ∧ d = p ^ r * q) := by
    intro d
    rw [mem_divisors_iff hm1]
    constructor
    · rintro ⟨hd1, hd⟩
      by_cases hqd : q ∣ d
      · rcases hqd with ⟨t, rfl⟩
        have ht1 : 1 ≤ t := by cases t with | zero => simp at hd1 | succ _ => omega
        have ht : t ∣ p ^ (i - 1) := by
          rw [Nat.mul_comm (p ^ (i - 1)) q] at hd
          exact Nat.dvd_of_mul_dvd_mul_left (by omega) hd
        rcases (divisors_prime_pow_mem hp ht1).mp ht with ⟨r, hri, rfl⟩
        exact Or.inr ⟨r, hri, Nat.mul_comm q (p ^ r)⟩
      · have hcop : Nat.Coprime d q := by
          unfold Nat.Coprime
          rcases hq.2 _ (Nat.gcd_dvd_right d q) with h1 | hq'
          · exact h1
          · exact absurd (hq' ▸ Nat.gcd_dvd_left d q) hqd
        have hdp : d ∣ p ^ (i - 1) := hcop.dvd_of_dvd_mul_right hd
        rcases (divisors_prime_pow_mem hp hd1).mp hdp with ⟨r, hri, rfl⟩
        exact Or.inl ⟨r, hri, rfl⟩
    · rintro (⟨r, hri, rfl⟩ | ⟨r, hri, rfl⟩)
      · exact ⟨Nat.one_le_pow _ _ (by omega),
               Nat.dvd_trans ((divisors_prime_pow_mem hp (Nat.one_le_pow _ _ (by omega))).mpr ⟨r, hri, rfl⟩)
                 ⟨q, rfl⟩⟩
      · exact ⟨Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (by omega),
               Nat.mul_dvd_mul
                 ((divisors_prime_pow_mem hp (Nat.one_le_pow _ _ (by omega))).mpr ⟨r, hri, rfl⟩)
                 (Nat.dvd_refl q)⟩
  -- Split into TWO cases: `q > p^(i - 1)` vs `∃ a ≤ i - 2, p^a < q ∧ q < p^(a + 1)`!
  by_cases hqbig : p ^ (i - 1) < q
  · -- Subcase A: q > p^(i - 1) → divisors = [1, p, ..., p^(i-1)] ++ [q, pq, ..., p^(i-1)q]!
    let L1 := (List.range i).map (fun r => p ^ r)
    let L2 := (List.range i).map (fun r => p ^ r * q)
    have hdiv_eq : divisors (p ^ (i - 1) * q) = L1 ++ L2 := by
      apply list_eq_of_strictly_sorted_iff (divisors_strictly_sorted _)
      · rw [List.pairwise_append]
        have hr : List.Pairwise (· < ·) (List.range i) := by
          have hgen : ∀ n, List.Pairwise (· < ·) (List.range n) := by
            intro n; induction n with
            | zero => simp
            | succ k ih =>
              rw [List.range_succ, List.pairwise_append]
              refine ⟨ih, by simp, ?_⟩
              intro x hx y hy; rw [List.mem_range] at hx; simp at hy; omega
          exact hgen i
        refine ⟨?_, ?_, ?_⟩
        · rw [List.pairwise_map]; exact hr.imp (fun {x y} h => Nat.pow_lt_pow_right hp2 h)
        · rw [List.pairwise_map]
          exact hr.imp (fun {x y} h => Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp2 h) (by omega))
        · intro x hx y hy
          rw [List.mem_map] at hx hy
          rcases hx with ⟨r, hr, rfl⟩
          rcases hy with ⟨s, hs, rfl⟩
          rw [List.mem_range] at hr hs
          have h1 : p ^ r ≤ p ^ (i - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : q ≤ p ^ s * q := by
            have : 1 ≤ p ^ s := Nat.one_le_pow s p (by omega)
            have := Nat.mul_le_mul_right q this; omega
          omega
      · intro d
        rw [hmem d, List.mem_append, List.mem_map, List.mem_map]
        simp only [List.mem_range]
        constructor
        · rintro (⟨r, hri, rfl⟩ | ⟨r, hri, rfl⟩)
          · exact Or.inl ⟨r, by omega, rfl⟩
          · exact Or.inr ⟨r, by omega, rfl⟩
        · rintro (⟨r, hri, rfl⟩ | ⟨r, hri, rfl⟩)
          · exact Or.inl ⟨r, by omega, rfl⟩
          · exact Or.inr ⟨r, by omega, rfl⟩
    -- Compute countShiftGaps S (L1 ++ L2)!
    have happ_bridge : ∀ (xs ys : List Nat) (a b : Nat),
        countShiftGaps S ((xs ++ [a]) ++ (b :: ys)) =
          countShiftGaps S (xs ++ [a]) + (if S * a ≤ b then 1 else 0) + countShiftGaps S (b :: ys) := by
      intro xs ys a b
      induction xs with
      | nil => simp [countShiftGaps]
      | cons u us ihu =>
        cases us with
        | nil => simp [countShiftGaps]; omega
        | cons v vs =>
          simp only [List.cons_append, countShiftGaps]
          have := ihu; simp only [List.cons_append] at this; omega
    have hL1_split : L1 = (List.range (i - 1)).map (fun r => p ^ r) ++ [p ^ (i - 1)] := by
      have hi' : i = (i - 1) + 1 := by omega
      simp only [L1]
      conv => lhs; rw [hi', List.range_succ, List.map_append]
      simp
    have hL2_split : L2 = q :: ((List.range (i - 1)).map (fun r => p ^ (r + 1) * q)) := by
      have hi' : i = (i - 1) + 1 := by omega
      simp only [L2]
      conv => lhs; rw [hi', List.range_succ_eq_map, List.map_cons, List.map_map]
      simp
    have hL1_cnt : countShiftGaps S L1 = if S ≤ p then i - 1 else 0 := by
      have hi' : i = (i - 1) + 1 := by omega
      simp only [L1]; rw [hi']
      exact countShiftGaps_geom S p (i - 1) (by omega)
    have hL2_cnt : countShiftGaps S L2 = if S ≤ p then i - 1 else 0 := by
      -- Scaling every element of L1 by q > 0 preserves `S * x ≤ y`!
      have hscale : ∀ l : List Nat, countShiftGaps S (l.map (· * q)) = countShiftGaps S l := by
        intro l
        induction l with
        | nil => rfl
        | cons u us ihu =>
          cases us with
          | nil => rfl
          | cons v vs =>
            simp only [List.map_cons] at ihu
            simp only [List.map_cons, countShiftGaps]
            have hiff : S * (u * q) ≤ v * q ↔ S * u ≤ v := by
              constructor
              · intro h
                have : (S * u) * q ≤ v * q := by grind
                exact Nat.le_of_mul_le_mul_right this (by omega)
              · intro h
                have : (S * u) * q ≤ v * q := Nat.mul_le_mul_right q h
                grind
            by_cases hc : S * u ≤ v
            · simp only [hc, hiff.mpr hc, ↓reduceIte, ihu]
            · have hnc : ¬ S * (u * q) ≤ v * q := fun h => hc (hiff.mp h)
              simp only [hc, hnc, ↓reduceIte, ihu]
      have hL2_eq : L2 = L1.map (· * q) := by simp [L1, L2, List.map_map]
      rw [hL2_eq, hscale, hL1_cnt]
    have htotal : countShiftGaps S (divisors (p ^ (i - 1) * q)) =
        (if S ≤ p then i - 1 else 0) + (if S * p ^ (i - 1) ≤ q then 1 else 0) + (if S ≤ p then i - 1 else 0) := by
      rw [hdiv_eq]
      conv => lhs; rw [hL1_split, hL2_split]
      rw [happ_bridge, ← hL1_split, ← hL2_split, hL1_cnt, hL2_cnt]
    exact Or.inl ⟨hqbig,htotal⟩
  · -- Subcase B: q ≤ p^(i - 1). Since p, q are distinct primes, q ≠ p^k for all k ≥ 0!
    have hq_ne_pow : ∀ k, q ≠ p ^ k := by
      intro k hk
      cases k with
      | zero => simp at hk; omega
      | succ k =>
        have hpq_dvd : p ∣ q := ⟨p ^ k, by rw [Nat.pow_succ'] at hk; exact hk⟩
        rcases hq.2 p hpq_dvd with h1 | hpeq
        · omega
        · exact hpq hpeq
    -- Find unique a ≤ i - 2 such that p^a < q < p^(a + 1)!
    have hex_a : ∃ a, a ≤ i - 2 ∧ p ^ a < q ∧ q < p ^ (a + 1) := by
      have haux : ∀ k, q < p ^ k → 1 ≤ k → ∃ a, a ≤ k - 1 ∧ p ^ a < q ∧ q < p ^ (a + 1) := by
        intro k
        induction k with
        | zero => intro _ h; omega
        | succ k ih =>
          intro hqlt _
          by_cases hprev : p ^ k < q
          · exact ⟨k, by omega, hprev, hqlt⟩
          · have hlt : q < p ^ k := by have := hq_ne_pow k; omega
            have hk1 : 1 ≤ k := by
              cases k with | zero => simp at hlt; omega | succ _ => omega
            rcases ih hlt hk1 with ⟨a, hak, h1, h2⟩
            exact ⟨a, by omega, h1, h2⟩
      have hlt : q < p ^ (i - 1) := by have := hq_ne_pow (i - 1); omega
      exact haux (i - 1) hlt (by omega)
    rcases hex_a with ⟨a, ha_le, hpa_lt, hq_lt⟩
    -- Construct the EXACT sorted divisor list of p^(i-1) * q in 3 blocks:
    --   B1 (bottom a elements): [1, p, ..., p^(a-1)] (length a)
    --   B2 (interleaved 2*(i-a) elements): [p^a, q, p^(a+1), p*q, ..., p^(i-1), p^(i-1-a)*q]
    --   B3 (top a elements): [p^(i-a)*q, ..., p^(i-1)*q] (length a)
    let B1 := (List.range a).map (fun r => p ^ r)
    let B2 := (List.range (i - a)).flatMap (fun r => [p ^ (a + r), p ^ r * q])
    let B3 := (List.range a).map (fun r => p ^ (i - a + r) * q)
    have hdiv_eq : divisors (p ^ (i - 1) * q) = B1 ++ B2 ++ B3 := by
      apply list_eq_of_strictly_sorted_iff (divisors_strictly_sorted _)
      · -- Pairwise `<` for `B1 ++ B2 ++ B3`
        have hr_pw : ∀ n, List.Pairwise (· < ·) (List.range n) := by
          intro n; induction n with
          | zero => simp
          | succ k ih =>
            rw [List.range_succ, List.pairwise_append]
            refine ⟨ih, by simp, ?_⟩
            intro x hx y hy; rw [List.mem_range] at hx; simp at hy; omega
        have hB1 : List.Pairwise (· < ·) B1 := by
          rw [List.pairwise_map]; exact (hr_pw a).imp (fun {x y} h => Nat.pow_lt_pow_right hp2 h)
        have hB3 : List.Pairwise (· < ·) B3 := by
          rw [List.pairwise_map]
          exact (hr_pw a).imp (fun {x y} h =>
            Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp2 (by omega)) (by omega))
        have hB2 : List.Pairwise (· < ·) B2 := by
          -- Induction on m = i - a!
          have haux : ∀ m, List.Pairwise (· < ·) ((List.range m).flatMap (fun r => [p ^ (a + r), p ^ r * q])) := by
            intro m
            induction m with
            | zero => simp
            | succ k ih =>
              rw [List.range_succ, List.flatMap_append, List.pairwise_append]
              refine ⟨ih, ?_, ?_⟩
              · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.pairwise_cons,
                           List.mem_singleton, forall_eq, List.Pairwise.nil, List.not_mem_nil,
                           false_implies, implies_true, and_true]
                have hp0 : 0 < p := by omega
                rw [Nat.pow_add, Nat.mul_comm (p ^ a) (p ^ k)]
                exact Nat.mul_lt_mul_of_pos_left hpa_lt (Nat.pow_pos hp0)
              · intro x hx y hy
                rw [List.mem_flatMap] at hx
                rcases hx with ⟨r, hr, hxr⟩
                rw [List.mem_range] at hr
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
                           List.not_mem_nil, or_false] at hxr hy
                -- Show x ≤ p^r * q < p^(a + k) ≤ y!
                have h1 : p ^ (a + r) < p ^ r * q := by
                  rw [Nat.pow_add, Nat.mul_comm (p ^ a) (p ^ r)]
                  exact Nat.mul_lt_mul_of_pos_left hpa_lt (Nat.pow_pos (by omega))
                have h2 : p ^ r * q < p ^ (a + k) := by
                  have hlt1 : p ^ r * q < p ^ r * p ^ (a + 1) :=
                    Nat.mul_lt_mul_of_pos_left hq_lt (Nat.pow_pos (by omega))
                  have hle2 : p ^ r * p ^ (a + 1) ≤ p ^ (a + k) := by
                    rw [← Nat.pow_add]
                    exact Nat.pow_le_pow_right (by omega) (by omega)
                  omega
                have h3 : p ^ (a + k) < p ^ k * q := by
                  rw [Nat.pow_add, Nat.mul_comm (p ^ a) (p ^ k)]
                  exact Nat.mul_lt_mul_of_pos_left hpa_lt (Nat.pow_pos (by omega))
                rcases hxr with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
          exact haux (i - a)
        rw [List.pairwise_append, List.pairwise_append]
        refine ⟨⟨hB1, hB2, ?_⟩, hB3, ?_⟩
        · intro x hx y hy
          rw [List.mem_map] at hx; rcases hx with ⟨r, hr, rfl⟩; rw [List.mem_range] at hr
          rw [List.mem_flatMap] at hy; rcases hy with ⟨s, hs, hys⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hys
          have h1 : p ^ r < p ^ a := Nat.pow_lt_pow_right hp2 hr
          have h2 : p ^ a ≤ p ^ (a + s) := Nat.pow_le_pow_right (by omega) (by omega)
          have h3 : p ^ (a + s) < p ^ s * q := by
            rw [Nat.pow_add, Nat.mul_comm (p ^ a) (p ^ s)]
            exact Nat.mul_lt_mul_of_pos_left hpa_lt (Nat.pow_pos (by omega))
          rcases hys with rfl | rfl <;> omega
        · intro x hx y hy
          rw [List.mem_map] at hy; rcases hy with ⟨s, hs, rfl⟩; rw [List.mem_range] at hs
          rw [List.mem_append] at hx
          have hy_ge : p ^ (i - a) * q ≤ p ^ (i - a + s) * q :=
            Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by omega) (by omega))
          rcases hx with hx1 | hx2
          · rw [List.mem_map] at hx1; rcases hx1 with ⟨r, hr, rfl⟩; rw [List.mem_range] at hr
            have h1 : p ^ r < p ^ a := Nat.pow_lt_pow_right hp2 hr
            have h2 : p ^ a < p ^ (i - a) * q := by
              have hle : p ^ a < q := hpa_lt
              have h1' : 1 ≤ p ^ (i - a) := Nat.one_le_pow _ _ (by omega)
              have := Nat.mul_le_mul_right q h1'; omega
            omega
          · rw [List.mem_flatMap] at hx2; rcases hx2 with ⟨r, hr, hxr⟩; rw [List.mem_range] at hr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hxr
            have h1 : p ^ (a + r) < p ^ r * q := by
              rw [Nat.pow_add, Nat.mul_comm (p ^ a) (p ^ r)]
              exact Nat.mul_lt_mul_of_pos_left hpa_lt (Nat.pow_pos (by omega))
            have h2 : p ^ r * q < p ^ (i - a) * q :=
              Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp2 hr) (by omega)
            rcases hxr with rfl | rfl <;> omega
      · intro d
        rw [hmem d, List.mem_append, List.mem_append]
        simp only [B1, B2, B3, List.mem_map, List.mem_flatMap, List.mem_range, List.mem_cons,
                   List.not_mem_nil, or_false]
        constructor
        · rintro (⟨r, hri, rfl⟩ | ⟨r, hri, rfl⟩)
          · by_cases hra : r < a
            · exact Or.inl (Or.inl ⟨r, hra, rfl⟩)
            · exact Or.inl (Or.inr ⟨r - a, by omega, Or.inl (by congr 1; omega)⟩)
          · by_cases hria : r < i - a
            · exact Or.inl (Or.inr ⟨r, hria, Or.inr rfl⟩)
            · exact Or.inr ⟨r - (i - a), by omega, by congr 1; congr 1; omega⟩
        · rintro ((⟨r, hr, rfl⟩ | ⟨r, hr, rfl | rfl⟩) | ⟨r, hr, rfl⟩)
          · exact Or.inl ⟨r, by omega, rfl⟩
          · exact Or.inl ⟨a + r, by omega, rfl⟩
          · exact Or.inr ⟨r, by omega, rfl⟩
          · exact Or.inr ⟨i - a + r, by omega, rfl⟩
    -- NOW COMPUTE `countShiftGaps S (B1 ++ B2 ++ B3)` EXACTLY!
    -- Notice:
    --   - `B1 ++ [p^a]` has `a` ratios of `p`
    --   - `B2` has `(i - a)` ratios of `q / p^a` AND `(i - a - 1)` ratios of `p^(a+1) / q`
    --   - `[p^(i-1-a)*q] ++ B3` has `a` ratios of `p`!
    -- Wait: notice `S * p^a ≤ q` vs `S * q ≤ p^(a+1)`!
    -- Key fact: if `S > p`, then ALL three conditions `S ≤ p`, `S * p^a ≤ q`, `S * q ≤ p^(a+1)` are FALSE!
    -- Because `q < p^(a+1) = p * p^a < S * p^a` AND `p^(a+1) = p * p^a < p * q < S * q`!
    have happ_mid : ∀ (xs ys : List Nat) (u v : Nat),
        countShiftGaps S (xs ++ (u :: v :: ys)) =
          countShiftGaps S (xs ++ [u]) + countShiftGaps S (u :: v :: ys) := by
      intro xs ys u v
      induction xs with
      | nil => simp [countShiftGaps]
      | cons w ws ihw =>
        cases ws with
        | nil => simp [countShiftGaps]
        | cons z zs =>
          rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, countShiftGaps, countShiftGaps]
          rw [List.cons_append, List.cons_append] at ihw
          rw [ihw]; omega
    have hB2_cnt : ∀ m (hm : 1 ≤ m),
        countShiftGaps S ((List.range m).flatMap (fun r => [p ^ (a + r), p ^ r * q])) =
          (if S * p ^ a ≤ q then m else 0) + (if S * q ≤ p ^ (a + 1) then m - 1 else 0) := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero =>
          have h1 : (List.range 1).flatMap (fun r => [p ^ (a + r), p ^ r * q]) = [p ^ a, q] := by
            simp
          rw [h1, countShiftGaps]
          by_cases hc : S * p ^ a ≤ q <;> by_cases hc2 : S * q ≤ p ^ (a + 1) <;> simp [hc, hc2, countShiftGaps]
        | succ k =>
          have hsplit :
              (List.range (k + 2)).flatMap (fun r => [p ^ (a + r), p ^ r * q]) =
              (List.range (k + 1)).flatMap (fun r => [p ^ (a + r), p ^ r * q]) ++
                [p ^ (a + (k + 1)), p ^ (k + 1) * q] := by
            rw [List.range_succ, List.flatMap_append]; simp
          have hlast :
              (List.range (k + 1)).flatMap (fun r => [p ^ (a + r), p ^ r * q]) =
              ((List.range k).flatMap (fun r => [p ^ (a + r), p ^ r * q]) ++ [p ^ (a + k)]) ++ [p ^ k * q] := by
            rw [List.range_succ, List.flatMap_append]
            simp [List.append_assoc]
          have happ2 : ∀ (xs : List Nat) (x y z : Nat),
              countShiftGaps S ((xs ++ [x]) ++ [y, z]) =
                countShiftGaps S (xs ++ [x]) + (if S * x ≤ y then 1 else 0) + (if S * y ≤ z then 1 else 0) := by
            intro xs x y z
            induction xs with
            | nil => simp [countShiftGaps]
            | cons u us ihu =>
              cases us with
              | nil => simp [countShiftGaps]; omega
              | cons v vs =>
                simp only [List.cons_append, countShiftGaps]
                have := ihu; simp only [List.cons_append] at this; omega
          rw [hsplit, hlast, happ2, ← hlast, ih (by omega)]
          have hiff1 : S * (p ^ k * q) ≤ p ^ (a + (k + 1)) ↔ S * q ≤ p ^ (a + 1) := by
            have heq : p ^ (a + (k + 1)) = p ^ k * p ^ (a + 1) := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [heq]
            have hpos : 0 < p ^ k := Nat.pow_pos (by omega)
            constructor
            · intro h
              have : p ^ k * (S * q) ≤ p ^ k * p ^ (a + 1) := by grind
              exact Nat.le_of_mul_le_mul_left this hpos
            · intro h
              have : p ^ k * (S * q) ≤ p ^ k * p ^ (a + 1) := Nat.mul_le_mul_left _ h
              grind
          have hiff2 : S * p ^ (a + (k + 1)) ≤ p ^ (k + 1) * q ↔ S * p ^ a ≤ q := by
            have heq : p ^ (a + (k + 1)) = p ^ (k + 1) * p ^ a := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [heq]
            have hpos : 0 < p ^ (k + 1) := Nat.pow_pos (by omega)
            constructor
            · intro h
              have : p ^ (k + 1) * (S * p ^ a) ≤ p ^ (k + 1) * q := by grind
              exact Nat.le_of_mul_le_mul_left this hpos
            · intro h
              have : p ^ (k + 1) * (S * p ^ a) ≤ p ^ (k + 1) * q := Nat.mul_le_mul_left _ h
              grind
          by_cases c1 : S * p ^ a ≤ q <;> by_cases c2 : S * q ≤ p ^ (a + 1)
          · simp only [c1, c2, hiff1.mpr c2, hiff2.mpr c1, ↓reduceIte]; omega
          · have nc2 : ¬ S * (p ^ k * q) ≤ p ^ (a + (k + 1)) := fun h => c2 (hiff1.mp h)
            simp only [c1, c2, hiff2.mpr c1, nc2, ↓reduceIte]
          · have nc1 : ¬ S * p ^ (a + (k + 1)) ≤ p ^ (k + 1) * q := fun h => c1 (hiff2.mp h)
            simp only [c1, c2, hiff1.mpr c2, nc1, ↓reduceIte]; omega
          · have nc1 : ¬ S * p ^ (a + (k + 1)) ≤ p ^ (k + 1) * q := fun h => c1 (hiff2.mp h)
            have nc2 : ¬ S * (p ^ k * q) ≤ p ^ (a + (k + 1)) := fun h => c2 (hiff1.mp h)
            simp only [c1, c2, nc1, nc2, ↓reduceIte]
    -- Now combine B1, B2, B3!
    have hB2_head : B2 = p ^ a :: q :: ((List.range (i - a - 1)).flatMap (fun r => [p ^ (a + (r + 1)), p ^ (r + 1) * q])) := by
      have him : i - a = (i - a - 1) + 1 := by omega
      simp only [B2]
      conv => lhs; rw [him, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp
    have hB1_cnt : countShiftGaps S (B1 ++ [p ^ a]) = if S ≤ p then a else 0 := by
      have h1 : B1 ++ [p ^ a] = (List.range (a + 1)).map (fun r => p ^ r) := by
        simp [B1, List.range_succ, List.map_append]
      rw [h1]
      exact countShiftGaps_geom S p a (by omega)
    have hB2_tail_eq : B1 ++ B2 ++ B3 = (B1 ++ B2) ++ B3 := rfl
    -- Split off B3 from the right: last element of B1 ++ B2 is `p^(i - a - 1) * q`!
    have hB12_cnt : countShiftGaps S (B1 ++ B2) =
        (if S ≤ p then a else 0) + (if S * p ^ a ≤ q then i - a else 0) + (if S * q ≤ p ^ (a + 1) then i - a - 1 else 0) := by
      conv => lhs; rw [hB2_head]
      rw [happ_mid, ← hB2_head, hB1_cnt, hB2_cnt (i - a) (by omega)]
      omega
    have hB3_cnt : countShiftGaps S (p ^ (i - a - 1) * q :: B3) = if S ≤ p then a else 0 := by
      -- `p^(i - a - 1) * q :: B3` is `((List.range (a + 1)).map (p ^ ·)).map (· * (p^(i - a - 1) * q))`!
      have hscale : ∀ (c : Nat), 1 ≤ c → ∀ l : List Nat,
          countShiftGaps S (l.map (· * c)) = countShiftGaps S l := by
        intro c hc l
        induction l with
        | nil => rfl
        | cons u us ihu =>
          cases us with
          | nil => rfl
          | cons v vs =>
            simp only [List.map_cons] at ihu
            simp only [List.map_cons, countShiftGaps]
            have hiff : S * (u * c) ≤ v * c ↔ S * u ≤ v := by
              constructor
              · intro h
                have : (S * u) * c ≤ v * c := by grind
                exact Nat.le_of_mul_le_mul_right this (by omega)
              · intro h
                have : (S * u) * c ≤ v * c := Nat.mul_le_mul_right c h
                grind
            by_cases hc' : S * u ≤ v
            · simp only [hc', hiff.mpr hc', ↓reduceIte, ihu]
            · have hnc' : ¬ S * (u * c) ≤ v * c := fun h => hc' (hiff.mp h)
              simp only [hc', hnc', ↓reduceIte, ihu]
      have hlist : p ^ (i - a - 1) * q :: B3 =
          ((List.range (a + 1)).map (fun r => p ^ r)).map (· * (p ^ (i - a - 1) * q)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map]
        simp only [Nat.pow_zero, Nat.one_mul, B3]
        congr 1
        apply List.map_congr_left
        intro r _
        simp only [Function.comp_apply]
        have heq : p ^ (i - a + r) = p ^ (r + 1) * p ^ (i - a - 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [heq, Nat.mul_assoc]
      rw [hlist, hscale _ (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (by omega)),
          countShiftGaps_geom S p a (by omega)]
    have hsplit_right : ∀ (xs ys : List Nat) (z : Nat),
        countShiftGaps S ((xs ++ [z]) ++ ys) = countShiftGaps S (xs ++ [z]) + countShiftGaps S (z :: ys) := by
      intro xs ys z
      induction xs with
      | nil => simp [countShiftGaps]
      | cons u us ihu =>
        cases us with
        | nil => simp [countShiftGaps]
        | cons v vs =>
          simp only [List.cons_append, countShiftGaps]
          have := ihu; simp only [List.cons_append] at this; omega
    have hB12_last : ∃ pre, B1 ++ B2 = pre ++ [p ^ (i - a - 1) * q] := by
      have him : i - a = (i - a - 1) + 1 := by omega
      refine ⟨B1 ++ (List.range (i - a - 1)).flatMap (fun r => [p ^ (a + r), p ^ r * q]) ++ [p ^ (a + (i - a - 1))], ?_⟩
      simp only [B2]
      conv => lhs; rw [him, List.range_succ, List.flatMap_append]
      simp [List.append_assoc]
    rcases hB12_last with ⟨pre, hpre⟩
    have htotal : countShiftGaps S (divisors (p ^ (i - 1) * q)) =
        (if S ≤ p then a else 0) +
        (if S * p ^ a ≤ q then i - a else 0) +
        (if S * q ≤ p ^ (a + 1) then i - a - 1 else 0) +
        (if S ≤ p then a else 0) := by
      rw [hdiv_eq, hpre, hsplit_right, ← hpre, hB12_cnt, hB3_cnt]
    exact Or.inr ⟨a,ha_le,hpa_lt,hq_lt,htotal⟩

theorem atCut (p q i a : Nat) (hp : IsPrime p) (hq : IsPrime q) (ne : p≠q)
 (hi : 3≤i) (ha : a≤i-2) (l : p^a<q) (u : q<p^(a+1)) :
 1+countShiftGaps 2 (divisors (p^(i-1)*q)) =
 1+a+(if 2*p^a≤q then i-a else 0)+(if 2*q≤p^(a+1) then i-a-1 else 0)+a := by
 have pp := hp.1
 rcases twoChains p q i 2 hp hq ne (by omega) (by decide) with ⟨big,_⟩|⟨b,_,lb,ub,g⟩
 · have := Nat.pow_le_pow_right (n:=p) (i:=a+1) (j:=i-1) (by omega) (by omega)
   omega
 · have e : b=a := by
    rcases Nat.lt_trichotomy b a with h|h|h
    · have := Nat.pow_le_pow_right (n:=p) (i:=b+1) (j:=a) (by omega) (by omega); omega
    · exact h
    · have := Nat.pow_le_pow_right (n:=p) (i:=a+1) (j:=b) (by omega) (by omega); omega
   subst b; rw [g]; simp only [pp,↓reduceIte]; omega

def Windows (i : Nat) := ∀ a : Nat, 1≤a → a≤i-2 → ∀ b : Bool,
 ∃ q, IsPrime q ∧ 3*3^a<2*q ∧ q<3^(a+1) ∧ (2*3^a≤q ↔ b=true)

theorem competitor (i j k p q : Nat) (h : IsMinT (2*i) j k)
 (hp : IsPrime p) (hq : IsPrime q) (pp : 3≤p) (pq : 3≤q) (ne : p≠q)
 (hit : 1+countShiftGaps 2 (divisors (p^(i-1)*q))=j) (hi : 3≤i) :
 k≤p^(i-1)*q := by
 have odd (r : Nat) (pr : IsPrime r) (r3 : 3≤r) : r%2=1 := by
  by_cases d : 2∣r
  · have := pr.2 2 d; omega
  · omega
 have cop : Nat.Coprime p q := by
  unfold Nat.Coprime
  rcases hp.2 _ (Nat.gcd_dvd_left p q) with one|e
  · exact one
  · have d : p∣q := e ▸ Nat.gcd_dvd_right p q
    have := hq.2 p d; omega
 have po : ∀ n, p^n%2=1 := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih,odd p hp pp]
 have om : p^(i-1)*q%2=1 := by rw [Nat.mul_mod,po,odd q hq pq]
 have m : 1≤p^(i-1)*q := by omega
 apply h.2.2.2 _ m
 · rw [oddDivCount,oddPart_of_odd m om,divisors_coprime_length (Nat.one_le_pow _ _ (by omega)) (by omega) (cop.pow_left _),
     divisors_prime_pow_length p _ hp]
   have eq : (divisors q).length=2 := by simpa using divisors_prime_pow_length q 1 hq
   rw [eq]; omega
 · have a := srs_miracle_formula 0 _ om m; simpa [hit] using a

theorem windowBound (i j k a : Nat) (h : IsMinT (2*i) j k) (w : Windows i)
 (hi : 3≤i) (lo : 1≤a) (ha : a≤i-2) (cases : j=2*a+1 ∨ j=i+a+1) :
 k<3^(i-1)*3^(a+1) := by
 obtain ⟨q,hq,l,u,t⟩ := w a lo ha (decide (j=i+a+1))
 have lb : 3 ≤ 3^a := Nat.pow_le_pow_right (n:=3) (i:=1) (by decide) lo
 have nq : 3≠q := by omega
 have s := atCut 3 q i a isPrime_3 hq nq hi ha (by omega) u
 have nt : ¬2*q≤3^(a+1) := by rw [Nat.pow_succ]; omega
 rw [if_neg nt] at s
 simp at t
 have hit : 1+countShiftGaps 2 (divisors (3^(i-1)*q))=j := by split at s <;> omega
 exact Nat.lt_of_le_of_lt (competitor _ _ _ _ _ h isPrime_3 hq (by omega) (by omega) nq hit hi)
   (Nat.mul_lt_mul_of_pos_left u (Nat.pow_pos (by omega)))


theorem doublePrime (i j k : Nat) (pi : IsPrime i) (oi : i%2=1) (h : IsMinT (2*i) j k)
 (hj : 3≤j) (w : Windows i) : k%2=1 := by
 have hi : 3≤i := by have := pi.1; omega
 by_cases ev : k%2=0
 · exfalso
   have lt : j<2*i := by have := obstruction h ev; omega
   obtain ⟨eq,om⟩ := oddPart_spec k h.1
   have pos : 1≤oddPart k := by omega
   let S := 2^(v2 k+1)
   have hv : 1≤v2 k := by
    by_cases e : v2 k=0
    · rw [e,Nat.pow_zero,Nat.one_mul] at eq; omega
    · omega
   have s4 : 4≤S := Nat.pow_le_pow_right (n:=2) (i:=2) (by decide) (by omega)
   have two : 2≤2^(v2 k) := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) hv
   have srs := srs_miracle_formula (v2 k) _ om pos
   rw [eq,h.2.2.1] at srs
   rcases classify_two_mul_prime_divisors pos pi oi h.2.1 with ⟨p,hp,e⟩|⟨p,q,hp,hq,ne,e⟩
   · have := powerCase h (by omega) hp e; omega
   rw [e] at eq srs om
   have p3 : 3≤p := by
    by_cases pe : p=2
    · rw [pe,show i-1=(i-2)+1 by omega,Nat.pow_succ] at om
      rw [Nat.mul_comm _ 2,Nat.mul_assoc] at om; omega
    · have := hp.1; omega
   have q3 : 3≤q := by
    by_cases qe : q=2
    · rw [qe] at om; omega
    · have := hq.1; omega
   have low : 2*(p^(i-1)*q)≤k := eq ▸ Nat.mul_le_mul_right (p^(i-1)*q) two
   have p5 (sp : S≤p) : 5≤p := by
    by_cases r : p=4
    · have := hp.2 2 (by rw [r]; decide); omega
    · omega
   have base (p5' : 5≤p) (a : Nat) (ha : a≤i-2) (qa : p^a<q)
       (jcase : j=2*a+1 ∨ j=i+a+1) : False := by
    by_cases az : a=0
    · have ji : j=i+1 := by omega
      have hit := atCut 5 3 i 0 isPrime_5 isPrime_3 (by decide) hi (by omega) (by decide) (by decide)
      simp at hit
      have up := competitor i j k 5 3 h isPrime_5 isPrime_3 (by decide) (by decide) (by decide)
       (by omega) hi
      have l := Nat.mul_le_mul (Nat.pow_le_pow_left p5' (i-1)) q3
      have : 0<k := h.1
      omega
    have up := windowBound i j k a h w hi (by omega) ha jcase
    have x : 3*3^(i-1)≤2*p^(i-1) := by
     have l := Nat.pow_le_pow_left p3 (i-2)
     have v := Nat.mul_le_mul_right (p^(i-2)) p5'
     rw [show i-1=i-2+1 by omega,Nat.pow_succ,Nat.pow_succ]; rw [Nat.mul_comm _ p]; omega
    have y := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left p3 a) qa
    have l := Nat.mul_le_mul x (Nat.le_of_lt y)
    rw [Nat.pow_succ 3 a] at up
    have g : 3^(i-1)*(3^a*3)=3*3^(i-1)*3^a := by grind
    rw [g] at up; rw [Nat.mul_assoc 2] at l; omega
   change j=1+countShiftGaps S _ at srs
   rcases twoChains p q i S hp hq ne (by omega) (by omega) with ⟨big,g⟩|⟨a,ha,l,u,g⟩
   · rw [g] at srs
     have sp : S≤p := by split at srs <;> split at srs <;> omega
     have ji : j=2*i-1 := by split at srs <;> split at srs <;> omega
     exact base (p5 sp) (i-2) (by omega) (Nat.lt_of_le_of_lt
       (Nat.pow_le_pow_right (by omega) (by omega)) big) (.inr (by omega))
   rw [g] at srs
   have sp : S≤p := by
    apply Classical.byContradiction; intro no
    have c1 := Nat.mul_le_mul_right (p^a) (Nat.le_of_not_ge no)
    have c2 := Nat.mul_le_mul_right q (Nat.le_of_not_ge no)
    have c3 := Nat.mul_lt_mul_of_pos_left l (show 0<p by omega)
    rw [Nat.pow_succ'] at u srs
    simp only [no,↓reduceIte] at srs
    split at srs <;> split at srs <;> omega
   simp only [sp,↓reduceIte] at srs
   by_cases c1 : S*p^a≤q
   · have ji : j=i+a+1 := by rw [if_pos c1] at srs; split at srs <;> omega
     exact base (p5 sp) a ha l (.inr ji)
   rw [if_neg c1] at srs
   by_cases c2 : S*q≤p^(a+1)
   · rw [if_pos c2] at srs
     by_cases az : a=0
     · have p9 : 9≤p := by
        have b := Nat.mul_le_mul s4 q3
        rw [az] at c2; simp at c2; omega
       have up := windowBound i j k (i/2) h w hi (by omega) (by omega) (.inl (by omega))
       have u1 := Nat.pow_le_pow_right (n:=3) (i:=i/2+1) (j:=i-1) (by decide) (by omega)
       have u2 := Nat.mul_le_mul_left (3^(i-1)) u1
       rw [←Nat.pow_add 3 (i-1) (i-1),←Nat.two_mul, Nat.pow_mul] at u2
       rw [show (3:Nat)^2=9 by decide] at u2
       have u3 := Nat.pow_le_pow_left p9 (i-1)
       have u4 := Nat.mul_le_mul_left (p^(i-1)) q3
       omega
     exact base (p5 sp) (a-1) (by omega) (Nat.lt_of_le_of_lt
      (Nat.pow_le_pow_right (by omega) (by omega)) l) (.inr (by omega))
   · rw [if_neg c2] at srs
     exact base (p5 sp) a ha l (.inl (by omega))
 · omega



-- Explicit small windows. For arbitrary i the external ingredient is Nagura's theorem.
set_option maxRecDepth 8000 in
theorem smallWindows (i : Nat) (hi : i≤13) : Windows i := by
 intro a lo ha b
 have h : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 := by omega
 rcases h with e1|e2|e3|e4|e5|e6|e7|e8|e9|e10|e11
 · subst a; cases b
   · exact ⟨5,isPrime_of_no_small_dvd (B:=3) (by decide) (by decide) (by decide +kernel),by decide⟩
   · exact ⟨7,isPrime_of_no_small_dvd (B:=3) (by decide) (by decide) (by decide +kernel),by decide⟩
 · subst a; cases b
   · exact ⟨17,isPrime_of_no_small_dvd (B:=5) (by decide) (by decide) (by decide +kernel),by decide⟩
   · exact ⟨19,isPrime_of_no_small_dvd (B:=5) (by decide) (by decide) (by decide +kernel),by decide⟩
 · subst a; cases b
   · exact ⟨41,isPrime_of_no_small_dvd (B:=7) (by decide) (by decide) (by decide +kernel),by decide⟩
   · exact ⟨59,isPrime_of_no_small_dvd (B:=8) (by decide) (by decide) (by decide +kernel),by decide⟩
 · subst a; cases b
   · exact ⟨127,isPrime_of_no_small_dvd (B:=12) (by decide) (by decide) (by decide +kernel),by decide⟩
   · exact ⟨163,isPrime_of_no_small_dvd (B:=13) (by decide) (by decide) (by decide +kernel),by decide⟩
 · subst a; cases b
   · exact ⟨367,isPrime_of_no_small_dvd (B:=20) (by decide) (by decide) (by decide +kernel),by decide⟩
   · exact ⟨487,isPrime_of_no_small_dvd (B:=23) (by decide) (by decide) (by decide +kernel),by decide⟩
 · subst a; cases b
   · exact ⟨1097,isPrime_of_no_small_dvd (B:=34) (by decide) (by decide) (by decide +kernel),by decide⟩
   · exact ⟨1459,isPrime_of_no_small_dvd (B:=39) (by decide) (by decide) (by decide +kernel),by decide⟩
 · subst a; cases b
   · exact ⟨3299,isPrime_of_no_small_dvd (B:=58) (by decide) (by decide) (by decide +kernel),by decide⟩
   · exact ⟨4391,isPrime_of_no_small_dvd (B:=67) (by decide) (by decide) (by decide +kernel),by decide⟩
 · subst a; cases b
   · exact ⟨9851,isPrime_of_no_small_dvd (B:=100) (by decide) (by decide) (by decide +kernel),by decide⟩
   · exact ⟨13127,isPrime_of_no_small_dvd (B:=115) (by decide) (by decide) (by decide +kernel),by decide⟩
 · subst a; cases b
   · exact ⟨29527,isPrime_of_no_small_dvd (B:=172) (by decide) (by decide) (by decide +kernel),by decide⟩
   · exact ⟨39367,isPrime_of_no_small_dvd (B:=199) (by decide) (by decide) (by decide +kernel),by decide⟩
 · subst a; cases b
   · exact ⟨88589,isPrime_of_no_small_dvd (B:=298) (by decide) (by decide) (by decide +kernel),by decide⟩
   · exact ⟨118127,isPrime_of_no_small_dvd (B:=344) (by decide) (by decide) (by decide +kernel),by decide⟩
 · subst a; cases b
   · exact ⟨265729,isPrime_of_no_small_dvd (B:=516) (by decide) (by decide) (by decide +kernel),by decide⟩
   · exact ⟨354301,isPrime_of_no_small_dvd (B:=596) (by decide) (by decide) (by decide +kernel),by decide⟩

theorem doubleSmall (i j k : Nat) (pi : IsPrime i) (oi : i%2=1) (h : IsMinT (2*i) j k)
 (hj : 3≤j) (ub : i≤13) : k%2=1 :=
 doublePrime i j k pi oi h hj (smallWindows i ub)

end SRSTriangle
#print axioms SRSTriangle.obstruction
#print axioms SRSTriangle.diagonal
#print axioms SRSTriangle.primeCase
#print axioms SRSTriangle.third
#print axioms SRSTriangle.doublePrime
#print axioms SRSTriangle.doubleSmall
