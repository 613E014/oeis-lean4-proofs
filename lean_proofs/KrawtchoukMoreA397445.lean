import KRowsR6
import KConvR6
namespace Krawtchouk
namespace More
set_option maxHeartbeats 3000000

theorem block (h b t : Nat) (e : b=2^h) (lb : 4≤b) (ht : t+b≤3*b) :
 ∃ f, J (U b) (cols b t)=sm (2^(b-1)) f ∧ near f (W b) := by
 let c := cols b t
 have sz : c.length=b := by simp [c,cols]
 have point (l : List Nat) :
     ∃ z : Int, J (U b) c l=2^(b-1)*(W b l+2*z) := by
  by_cases k : l.length=b
  · have good (r : List Nat) : (2:Int)^h ∣ moment (U b) c r := by
     obtain ⟨x,u⟩ := blockMoment h b e lb t r ht
     exact ⟨_,u⟩
    obtain ⟨y,hy⟩ := leading (U b) c h good l (by intro hl;rw [hl] at k;simp at k;omega) (by omega)
    obtain ⟨x,hx⟩ := blockMoment h b e lb t l ht
    change moment (U b) c l=_ at hx
    obtain ⟨a,ha,pa⟩ := facAux h (b-1) (by omega)
    have o := pa.mp (by omega)
    have oz : a=2*(a/2)+1 := by omega
    have ep : (2:Int)^b=2^(b-1)*2 := by
     conv => lhs;rw [show b=b-1+1 by omega,Int.pow_succ]
    rw [←same _ _ _ (by omega),k,hx,ep,←Int.mul_assoc,Int.mul_comm (sf _),ha] at hy
    rw [model _ (by omega),ite_eq_left k]
    exact ⟨y+a*x+a/2*(1+(l.sum:Int)),by grind⟩
  · exact ⟨0,by rw [degree _ _ _ (by omega),model _ (by omega),ite_eq_right k];simp⟩
 let f : FunL := fun l => J (U b) c l / 2^(b-1)
 have hp : 0<(2:Int)^(b-1) := Int.pow_pos (by decide)
 have fp (l) : ∃ z : Int, f l=W b l+2*z := by
  obtain ⟨z,hz⟩ := point l
  exact ⟨z,by unfold f;rw [hz,Int.mul_ediv_cancel_left _ (Int.ne_of_gt hp)]⟩
 refine ⟨f,?_,nearOf _ _ fp⟩
 funext l
 obtain ⟨z,hz⟩ := point l
 change J (U b) c l=2^(b-1)*(J (U b) c l/2^(b-1))
 rw [hz,Int.mul_ediv_cancel_left _ (Int.ne_of_gt hp)]

theorem ranges (b : Nat) :
 List.range (3*b)=cols b 0++(cols b b++cols b (b+b)) := by
 have app (t : Nat) : List.range (t+b)=List.range t++cols b t := by
  unfold cols
  induction b with
  | zero => simp
  | succ b ih => rw [←Nat.add_assoc,List.range_succ,ih,List.range_succ];simp
 have z : cols b 0=List.range b := by simp [cols]
 rw [show 3*b=b+b+b by omega,app,app,z,List.append_assoc]

theorem evenSum (b : Nat) (hb : b%4=0) : (List.range (3*b)).sum%2=0 := by
 have aux (n : Nat) : (List.range (4*n)).sum%2=0 := by
  induction n with
  | zero => decide
  | succ n ih =>
   rw [show 4*(n+1)=4*n+1+1+1+1 by omega,List.range_succ,List.range_succ,List.range_succ,List.range_succ]
   simp only [List.sum_append,List.sum_singleton];omega
 rw [show 3*b=4*(3*b/4) by omega]; exact aux _

theorem normalized (h b : Nat) (e : b=2^h) (lb : 4≤b) (hb : b%4=0) :
 Exact (perm (3*b) (U b)) (3*b-2) := by
 let l := List.range (3*b)
 have len : l.length=3*b := List.length_range
 obtain ⟨f,pf,af⟩ := block h b 0 e lb (by omega)
 obtain ⟨g,pg,ag⟩ := block h b b e lb (by omega)
 obtain ⟨t,pt,at'⟩ := block h b (b+b) e lb (by omega)
 have z : W b []=0 := by rw [model _ (by omega),ite_eq_right (by simp;omega)]
 obtain ⟨x,hx⟩ := replaceThree z af ag at' l
 obtain ⟨y,hy⟩ := wCube b (by omega) l (evenSum b hb)
 obtain ⟨w,hw⟩ := cube h b e l len
 have r : (f ⊛ (g ⊛ t)) l=2*(2*(x+y+w)+1) := by omega
 change Exact (permOn (U b) l (List.range (3*b))) _
 rw [←permJ _ _ _ List.nodup_range rfl,ranges b,concat,concat,pf,pg,pt,smL,smL,smR,smR,smR]
 refine ⟨x+y+w,?_⟩
 rw [←ranges b]
 simp only [sm];rw [r]
 rw [show 3*b-2=(b-1)+((b-1)+((b-1)+1)) by omega,Int.pow_add,Int.pow_add,Int.pow_add,Int.pow_one]
 ac_rfl


theorem prodFact (b : Nat) : ((List.range (3*b)).map (factor b)).prod=2^b := by
 have eq (t : Nat) (x : Int) (h : ∀ i<b, factor b (t+i)=x) :
     ((cols b t).map (factor b)).prod=x^b := by
  have aux (n : Nat) (l : n≤b) :
      (((List.range n).map (fun i=>t+i)).map (factor b)).prod=x^n := by
   induction n with
   | zero => simp
   | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_append,List.prod_append,
      ih (by omega),Int.pow_succ]
    simp [h n l]
  exact aux b (Nat.le_refl _)
 rw [ranges,List.map_append,List.map_append,List.prod_append,List.prod_append,
  eq 0 1 (by intro i hi;unfold factor Mid;rw [ite_eq_right (by omega)]),
  eq b 2 (by intro i hi;unfold factor Mid;rw [ite_eq_left (by omega)]),
  eq (b+b) 1 (by intro i hi;unfold factor Mid;rw [ite_eq_right (by omega)])]
 rw [Int.one_pow,Int.one_mul,Int.mul_one]

theorem restore (h b : Nat) (e : b=2^h) :
 perm (3*b) (K (3*b-1)) = 2^b*perm (3*b) (U b) := by
 let r := List.range (3*b)
 have nd : r.Nodup := List.nodup_range
 unfold perm
 rw [transposed (K _) _ _ nd nd rfl, transposed (U b) _ _ nd nd rfl,←prodFact b,←scaleCol]
 apply congrP
 intro i hi j hj
 exact (normalize h b e j i (List.mem_range.mp hj) (List.mem_range.mp hi)).symm

end More
/-- The second nonvanishing family. -/
theorem triplePowerValuation (h : Nat) (hh : 2≤h) :
 Exact (perm (3*2^h) (K (3*2^h-1))) (4*2^h-2) := by
 have p : 4≤2^h := Nat.pow_le_pow_right (n:=2) (i:=2) (by decide) hh
 have z : 2^h%4=0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hh)
 obtain ⟨x,hx⟩ := More.normalized h _ rfl p z
 refine ⟨x,?_⟩
 rw [More.restore h _ rfl,hx,←Int.mul_assoc,←Int.pow_add,show 2^h+(3*2^h-2)=4*2^h-2 by omega]

theorem triplePowerNonzero (h : Nat) (hh : 2≤h) :
 perm (3*2^h) (K (3*2^h-1)) ≠ 0 := by
 obtain ⟨x,hx⟩ := triplePowerValuation h hh
 rw [hx]
 exact Int.mul_ne_zero (Int.ne_of_gt (Int.pow_pos (by decide))) (by omega)

end Krawtchouk
#print axioms Krawtchouk.More.blockMoment
#print axioms Krawtchouk.More.normalized
#print axioms Krawtchouk.triplePowerValuation
#print axioms Krawtchouk.triplePowerNonzero


