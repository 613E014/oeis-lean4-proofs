import DigProdCoreR6
open SRSTriangle
namespace DigProd
open Cert

def chunk (s : Nat) (d : List Nat) (b k v : Nat) : Cert → Bool
| stop => k==v
| skip t => avoid k && chunk s d b (k+1) v t
| node z l r =>
 let f := ext k (rest k d) d
 decide (b≤z ∧ b^22*k^21≤(z-b)^22) &&
 (s*k≤798 || F f 1 < s*k) && test (s*k) f z k l && chunk s d b (k+1) v r

theorem joinT {s d b k v t} (h : chunk s d b k v t) (r : ∃ w, test s d b v w) :
 ∃ w, test s d b k w := by
 induction t generalizing k with
 | stop => simp [chunk] at h; exact h.symm ▸ r
 | skip t ih =>
  simp only [chunk,Bool.and_eq_true] at h
  obtain ⟨w,q⟩ := ih h.2
  exact ⟨skip w, by simp [test,h.1,q]⟩
 | node z l t _ ih =>
  simp only [chunk,Bool.and_eq_true] at h
  obtain ⟨w,q⟩ := ih h.2
  exact ⟨node z l w, by rw [test,Bool.and_eq_true]; exact ⟨by simpa only [Bool.and_eq_true] using h.1,q⟩⟩

def Valid (s : Nat) (d : List Nat) (b k : Nat) := ∃ w, test s d b k w
theorem connect (s : Nat) (d : List Nat) (b k z : Nat)
 (a : b≤z ∧ b^22*k^21≤(z-b)^22)
 (g : s*k≤798 ∨ F (ext k (rest k d) d) 1<s*k)
 (l : Valid (s*k) (ext k (rest k d) d) z k)
 (r : Valid s d b (k+1)) : Valid s d b k := by
 obtain ⟨x,l⟩ := l
 obtain ⟨y,r⟩ := r
 exact ⟨node z x y,by simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq];exact ⟨⟨⟨a,g⟩,l⟩,r⟩⟩
theorem finish (s : Nat) (d : List Nat) (b : Nat) (hs : 1≤s) (z : s≤798 ∨ F d 1<s)
 (v : Valid s d b 11) : Cover s d → Big d b → Goal s 11 := by
 obtain ⟨t,h⟩ := v
 exact accept s d b t hs z h
end DigProd
namespace DigProd

def row (d : List Nat) (b h : Nat) :=
 all (fun r => decide ((D*Q (10+h) r d)^22≤b^22*(10*(10+h))^21)) 10

def panel (d : List Nat) (b i : Nat) :=
 all (fun j => row d b (10*i+j)) 10

theorem all_of {n : Nat} {p : Nat → Bool} (h : ∀ i, i<n → p i) : all p n := by
 induction n with
 | zero => rfl
 | succ n ih => rw [all,h _ (by omega),ih (fun i t => h i (by omega))]; rfl
theorem panels {d b} (h0 : panel d b 0) (h1 : panel d b 1) (h2 : panel d b 2)
 (h3 : panel d b 3) (h4 : panel d b 4) (h5 : panel d b 5)
 (h6 : panel d b 6) (h7 : panel d b 7) (h8 : panel d b 8) : pref d b := by
 have h : ∀ i, i<9 → panel d b i := by
  intro i hi
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
  rcases this with h|h|h|h|h|h|h|h|h <;> subst i  
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
 apply all_of
 intro i hi
 have u : row d b (10*(i/10)+i%10) := each (h (i/10) (by omega)) (i:=i%10) (by omega)
 rw [Nat.div_add_mod] at u; exact u
end DigProd

