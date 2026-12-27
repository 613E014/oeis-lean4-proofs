import DAssemblyR6
import DReductionR6
namespace DigProd
open SRSTriangle
set_option maxHeartbeats 2000000

theorem noTen (n : Nat) (hn : 1≤n) (h : ¬10∣n) : Win n := by
 by_cases e : 2∣n
 · exact branch (stage2x1 seed) two n hn (.inl ⟨rfl,by omega⟩)
 exact branch (stage5x1 seed) isPrime_5 n hn (.inr ⟨rfl,e⟩)

/-- Strict deficit after the last excess at 798. -/
theorem lt_self_of_gt_798 (n : Nat) (h : 798<n) : a n<n := reduceTen noTen n h

/-- Complete list of positive fixed points. -/
theorem eq_self_iff (n : Nat) (h : 1≤n) :
 a n=n ↔ n=1 ∨ n=14 ∨ n=27 ∨ n=156 ∨ n=196 := by
 by_cases g : 798<n
 · have := lt_self_of_gt_798 _ g; omega
 have t := finite n h (by omega)
 simp only [check,decide_eq_true_eq] at t
 exact t.2.2
theorem lastExcess : a 798=933 := by decide +kernel
end DigProd
#print axioms DigProd.lt_self_of_gt_798
#print axioms DigProd.eq_self_iff
#print axioms DigProd.lastExcess
