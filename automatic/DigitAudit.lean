import Odd
import Canopy

namespace Erdos332.DigitAudit

def input (A : Set ℕ) : Prop :=
  ∀ R N : ℕ, ∃ t : ℕ, N ≤ t ∧
    ∀ x ≤ R, Odd.Digits x true → t + x ∈ A ∧ t + 2*x ∈ A

def concrete : Set ℕ :=
  {z | ∃ k x : ℕ, x < 4^k ∧ Odd.Digits x true ∧
       (z = 2*4^k + x ∨ z = 2*4^k + 2*x)}

theorem exact_signature (A : Set ℕ) : input A → HasBoundedGaps (D_A A) :=
  Odd.erdos_332 A

theorem concrete_works : input concrete := Odd.sample_answer

theorem sharp (M : ℕ) :
    (∀ z : ℤ, ∃ d ∈ D_A concrete, z ≤ d ∧ d < z + (M : ℤ)) ↔ 5 ≤ M :=
  Odd.sample_exact M

theorem progression_free {x y z : ℕ}
    (a : x ∈ concrete) (b : y ∈ concrete) (c : z ∈ concrete)
    (e : x+y=2*z) : x = z ∧ y = z :=
  Odd.sample_no_three a b c e

theorem four_missing {d : ℤ} (lo : 433 ≤ d) (hi : d ≤ 436) :
    d ∉ D_A concrete := Odd.four_missing lo hi

theorem grid (A : Set ℕ) (c : ℤ) (hc : 0 < c) (h : Lifts.Towers A c) :
    ∀ (N : ℕ) (z : ℤ), window A (3*c-2).toNat N z :=
  Lifts.gaps hc h

theorem grid_implication (A : Set ℕ) :
    (∃ c : ℤ, 0 < c ∧ Lifts.Towers A c) → HasBoundedGaps (D_A A) :=
  Lifts.erdos_332 A

open Set

theorem grid_bound (A : Set ℕ) (c : ℤ) (hc : 0 < c) (h : Lifts.Towers A c)
    (z : ℤ) : ∃ d ∈ D_A A, z ≤ d ∧ d < z + (3*c-2) := by
  by_contra hn
  have small : ∀ d ∈ Ico z (z+(3*c-2)), (witnesses A d).Finite := by
    intro d hd
    by_contra hi
    exact hn ⟨d,hi,hd.1,hd.2⟩
  obtain ⟨B,hB⟩ := (((finite_Ico z (z+(3*c-2))).biUnion small).image Prod.fst).bddAbove
  obtain ⟨a,b,ha,hb,ha',_,hl,hu⟩ := grid A c hc h (B+1) z
  have bound : a ≤ B := by
    apply hB
    have hu' : (a : ℤ) - b < z + (3*c-2) := by omega
    exact ⟨(a,b), mem_biUnion ⟨hl,hu'⟩ ⟨ha,hb,rfl⟩, rfl⟩
  omega

#print axioms exact_signature
#print axioms concrete_works
#print axioms sharp
#print axioms progression_free
#print axioms four_missing
#print axioms grid
#print axioms grid_implication
#print axioms grid_bound
end Erdos332.DigitAudit
