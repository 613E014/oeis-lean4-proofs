import KCheck44R6
namespace Krawtchouk.More
set_option maxHeartbeats 3000000

theorem eprod (a b : Nat) :
 E a ⊛ E b=sm (binom (a+b) a) (E (a+b)) := by
 induction a generalizing b with
 | zero => rw [unit,Nat.zero_add,binom];funext l;simp [sm]
 | succ a ih =>
  induction b with
  | zero =>
   rw [comm,unit,Nat.add_zero,asChoose,SRSTriangle.choose_self];funext l;simp [sm]
  | succ b it =>
   have eq (i u : Nat) : pre i (E (u+1))=E u := by funext t;simp [pre,E]
   funext l
   cases l with
   | nil => simp [cv,sm,E]
   | cons i l =>
    rw [cv,eq,eq,ih,it]
    rw [show a+(b+1)=a+b+1 by omega,show a+1+b=a+b+1 by omega,
       show a+1+(b+1)=a+b+1+1 by omega]
    conv => rhs;arg 1;arg 1;rw [binom]
    simp [sm,E];split <;> simp <;> grind

theorem nAdd {a b f g : FunL} (h : near f a) (k : near g b) :
 near (f ⊛ g) (a ⊛ b) := by
 obtain ⟨x,rfl⟩ := h;obtain ⟨y,rfl⟩ := k
 rw [addL,addR,smL,smR]
 apply nearOf;intro l
 simp only [sm,add];exact ⟨(a ⊛ y) l + (x ⊛ add b (sm 2 y)) l,by omega⟩
theorem nTrans {a b c : FunL} (h : near a b) (k : near b c) : near a c := by
 obtain ⟨x,rfl⟩ := h;obtain ⟨y,rfl⟩ := k
 exact nearOf _ _ (fun l=>⟨y l+x l,by simp only [sm,add];omega⟩)

theorem wprod (a b : Nat) (odd : binom (a+1+(b+1)) (a+1)%2=1) :
 near (W (a+1) ⊛ W (b+1)) (W (a+1+(b+1))) := by
 have xx : ∃ t, X (a+1) ⊛ X (b+1)=sm 2 t := by
  obtain ⟨u,e⟩ := sq (L idx) rfl
  unfold X; rw [switch,e,smL];exact ⟨_,rfl⟩
 obtain ⟨t,e⟩ := xx
 have cross (a b : Nat) : X (a+1) ⊛ E (b+1) =
    sm (binom (a+b+1) a) (X (a+b+1+1)) := by
  unfold X; rw [Nat.add_sub_cancel,Nat.add_sub_cancel,assoc,eprod,smR,Nat.add_assoc]
 unfold W
 rw [addL,addR,addR,e,cross,comm (E (a+1)) (X _),cross,
   eprod,show b+a=a+b by omega,show a+1+(b+1)=a+b+1+1 by omega]
 have eq : binom (a+b+1) b=binom (a+b+1) (a+1) := by
  rw [asChoose,asChoose,←SRSTriangle.choose_symm (a+b+1) b (by omega),show a+b+1-b=a+1 by omega]
 rw [eq]
 rw [show a+1+(b+1)=a+b+1+1 by omega] at odd
 let k := binom (a+b+1+1) (a+1)
 have val : (k:Int)=2*((k:Int)/2)+1 := by unfold k;omega
 have g : (binom (a+b+1) (a+1):Int)+(binom (a+b+1) a:Int)=k := by
  unfold k
  conv => rhs;rw [binom]
  omega
 apply nearOf
 intro l
 refine ⟨t l+((k:Int)/2)*(E (a+b+1+1) l+X (a+b+1+1) l),?_⟩
 simp only [add,sm];grind

theorem joined {a b : Nat} {f g : FunL} (ha : 1≤a) (hb : 1≤b)
 (od : binom (a+b) a%2=1) (h : near f (W a)) (k : near g (W b)) :
 near (f ⊛ g) (W (a+b)) := by
 cases a with
 | zero => omega
 | succ a =>
  cases b with
  | zero => omega
  | succ b => exact nTrans (nAdd h k) (wprod a b od)


theorem genWt {n : Nat} {M : Mat} (sn : 1<n) (a : ∀ i, Nice n (M i) i) (l : List Nat) :
 Nice n (wt M l) l.sum := by
 induction l with
 | nil =>
  refine ⟨fun _=>0,⟨?_,?_⟩,by simp [wt],by simp⟩
  · intro a j _;simp
  · intro j _;simp [wt]
 | cons i l ih => exact niceProd (by omega) (a i) ih



theorem genMoment {n : Nat} {M : Mat} (a : ∀ i, Nice n (M i) i) (h b : Nat) (e : b=2^h) (lb : 4≤b) (t : Nat)
 (l : List Nat) (ht : t+b≤n) :
 ∃ z : Int, moment M (cols b t) l=2^h*(1+(l.sum:Int)+2*z) := by
 obtain ⟨g,v,a,c⟩ := genWt (by omega) a l
 have h1 : 1≤h := by by_cases k : h=0 <;> simp_all <;> omega
 obtain ⟨z,hz⟩ := momentSlope (slopeShift v t b ht) h h1 (by omega)
 have o := parity (varied v) t (by omega)
 have r := parity v.1 t (by omega)
 rw [Nat.add_zero,←e] at hz
 let x := (wt M l t + g t - 1 - (l.sum:Int))/2
 have ex : wt M l t + g t=1+(l.sum:Int)+2*x := by unfold x;omega
 refine ⟨x+z,?_⟩
 unfold moment cols
 rw [List.map_map]
 change S (fun j=>wt M l (t+j)) b=_
 rw [hz,ex];grind

theorem genBlock {n : Nat} {M : Mat} (a : ∀ i, Nice n (M i) i) (h b t : Nat) (e : b=2^h) (lb : 4≤b) (ht : t+b≤n) :
 ∃ f, J M (cols b t)=sm (2^(b-1)) f ∧ near f (W b) := by
 let c := cols b t
 have sz : c.length=b := by simp [c,cols]
 have point (l : List Nat) :
     ∃ z : Int, J M c l=2^(b-1)*(W b l+2*z) := by
  by_cases k : l.length=b
  · have good (r : List Nat) : (2:Int)^h ∣ moment M c r := by
     obtain ⟨x,u⟩ := genMoment a h b e lb t r ht
     exact ⟨_,u⟩
    obtain ⟨y,hy⟩ := leading M c h good l (by intro hl;rw [hl] at k;simp at k;omega) (by omega)
    obtain ⟨x,hx⟩ := genMoment a h b e lb t l ht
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


theorem valuation44 : Exact (perm 44 (K 43)) 89 := by
 obtain ⟨f,pf,af⟩ := genBlock nice44 2 4 0 rfl (by decide) (by decide)
 obtain ⟨g,pg,ag⟩ := genBlock nice44 3 8 4 rfl (by decide) (by decide)
 obtain ⟨t,pt,at'⟩ := genBlock nice44 5 32 12 rfl (by decide) (by decide)
 have v : near (g ⊛ t) (W 40) :=
   joined (by decide : 1≤8) (by decide : 1≤32) (by decide +kernel) ag at'
 have u : near (f ⊛ (g ⊛ t)) (W 44) :=
   joined (by decide : 1≤4) (by decide : 1≤40) (by decide +kernel) af v
 obtain ⟨z,hz⟩ := u
 have r : (f ⊛ (g ⊛ t)) (List.range 44)=2*(473+z (List.range 44))+1 := by
  rw [hz]; simp only [add,sm,model 44 (by decide),List.length_range,ite_true,
   show (List.range 44).sum=946 by decide +kernel];omega
 have eq : List.range 44=cols 4 0++(cols 8 4++cols 32 12) := by decide +kernel
 rw [recover44]
 unfold perm
 rw [←permJ _ _ _ List.nodup_range rfl]
 conv => lhs;rhs;arg 2;rw [eq]
 rw [concat,concat,pf,pg,pt,smL,smL,smR,smR,smR]
 exact ⟨473+z (List.range 44),by simp only [sm];rw [r];omega⟩

end Krawtchouk.More
#print axioms Krawtchouk.More.valuation44

