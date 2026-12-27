import Excursions332

/-! Proposed general answer to the main Formal Conjectures question.
The signature and the definitions in Criterion are checked independently.
Whether the condition qualifies as a solution is a mathematical judgment. -/
namespace Erdos332
open Set Staircase
set_option autoImplicit false

/-- An ordered subsequence. Only alternate gaps are measured.
They have bounded changes per step, return to a bounded range, and
are unbounded. The gaps skipped between successive pairs are free. -/
def erdos_332.answer (A : Set ℕ) : Prop :=
  ∃ C : ℕ, Excursions A C

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) :=
  (erdos_332_excursions A).mp

theorem necessity (A : Set ℕ) : HasBoundedGaps (D_A A) → erdos_332.answer A :=
  (erdos_332_excursions A).mpr

/-- The same constant in both directions. All arithmetic on the left is
in the input sequence, with no reference to a recurrent distance. -/
theorem sharp_answer (A : Set ℕ) (C : ℕ) :
    (∃ x y : ℕ → ℕ,
      (∀ i, x i ∈ A ∧ y i ∈ A ∧ x i < y i ∧ y i < x (i+1)) ∧
      (∀ i, y (i+1) + x i ≤ x (i+1) + y i + C ∧
            y i + x (i+1) ≤ x i + y (i+1) + C) ∧
      (∀ N, ∃ i ≥ N, y i ≤ x i + C) ∧
      (∀ B, ∃ i, x i + B < y i)) ↔
    (C > 0 ∧ ∀ z : ℤ, ∃ d : ℤ,
      Set.Infinite { (a,b) : ℕ × ℕ | a ∈ A ∧ b ∈ A ∧ (a:ℤ)-b = d } ∧
      z ≤ d ∧ d < z + (C:ℤ)) :=
  excursions_iff A C

end Erdos332
