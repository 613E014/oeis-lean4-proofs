import DigProdCoreR6
namespace DigProd
set_option maxHeartbeats 20000000
set_option maxRecDepth 6000

def check (n : Nat) : Bool :=
 decide (a n ≤ 2*n ∧ (400≤n → 5*a n < 6*n) ∧
    (a n = n ↔ n=1 ∨ n=14 ∨ n=27 ∨ n=156 ∨ n=196))
def segment (u : Nat) := all (fun i => check (20*u+i+1)) 20
theorem finite (n : Nat) (hn : 1≤n) (h : n≤798) : check n := by
 have get : ∀ u, u<40 → segment u := by
  intro u hu
  have alt : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 ∨ u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 ∨ u=15 ∨ u=16 ∨ u=17 ∨ u=18 ∨ u=19 ∨ u=20 ∨ u=21 ∨ u=22 ∨ u=23 ∨ u=24 ∨ u=25 ∨ u=26 ∨ u=27 ∨ u=28 ∨ u=29 ∨ u=30 ∨ u=31 ∨ u=32 ∨ u=33 ∨ u=34 ∨ u=35 ∨ u=36 ∨ u=37 ∨ u=38 ∨ u=39 := by omega
  rcases alt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
 have a : check (20*((n-1)/20)+(n-1)%20+1) :=
    each (get ((n-1)/20) (by omega)) (i:=(n-1)%20) (by omega)
 rw [Nat.div_add_mod,Nat.sub_add_cancel hn] at a
 exact a
end DigProd
