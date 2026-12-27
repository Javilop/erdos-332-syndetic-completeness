import Checks332

/-! Expanded target for the short independent check. -/
namespace Erdos332
open Set Staircase
set_option autoImplicit false

example (A : Set ℕ) (C : ℕ) :
    (∃ x y : ℕ → ℕ,
      (∀ i, x i ∈ A ∧ y i ∈ A ∧ x i < y i ∧ y i < x (i+1)) ∧
      (∀ i, y (i+1) + x i ≤ x (i+1) + y i + C ∧
            y i + x (i+1) ≤ x i + y (i+1) + C) ∧
      (∀ N, ∃ i ≥ N, y i ≤ x i + C) ∧
      (∀ B, ∃ i, x i + B < y i)) ↔
    (C > 0 ∧ ∀ z : ℤ, ∃ d : ℤ,
      Set.Infinite { (a,b) : ℕ × ℕ | a ∈ A ∧ b ∈ A ∧ (a:ℤ)-b = d } ∧
      z ≤ d ∧ d < z + (C:ℤ)) :=
  sharp_answer A C

example : ¬ HasBoundedGaps (D_A {a | ∃ n : ℕ, n*n ≤ a ∧ a ≤ n*n+1}) :=
  Tests.obstruction

end Erdos332

#print axioms Erdos332.mem_iff
#print axioms Erdos332.erdos_332
#print axioms Erdos332.necessity
#print axioms Erdos332.sharp_answer
#print axioms Erdos332.Staircase.excursions_of_bound
#print axioms Erdos332.Staircase.of_rising_pairs
#print axioms Erdos332.Staircase.excursions_iff
#print axioms Erdos332.Staircase.erdos_332_excursions
#print axioms Erdos332.Tests.obstruction
#print axioms Erdos332.Tests.drop_returns
#print axioms Erdos332.Tests.drop_unbounded
#print axioms Erdos332.Tests.drop_steps
#print axioms Erdos332.Tests.drop_order
