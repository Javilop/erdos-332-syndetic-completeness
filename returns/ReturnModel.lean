import ReturnStep
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Set Topology Filter

/-! Two observations of a torus orbit, at a sparse clock and at
ordinary times. No condition on the differences occurs in the model. -/
namespace Erdos332.Returns
set_option autoImplicit false
noncomputable section

def Near (x y r : ℝ) : Prop := ∃ k : ℤ, |x - k - y| < r
def Primary (q : ℕ → ℕ) (ρ : ℕ → ℝ) (α : ℝ) (j : ℕ) : Prop :=
  Near (α * q j) 0 (ρ j) ∧ Near (α * (q j : ℝ)^2) 0 (ρ j)
def Regular (q : ℕ → ℕ) (ρ : ℕ → ℝ) (α β : ℝ) (n : ℕ) : Prop :=
  q 0 ≤ n ∧ (∀ j, q j ≤ n → Near (β*n) 0 (ρ j)) ∧ Near (α*(n:ℝ)^2) (1/2) (1/16)
def Sample (q : ℕ → ℕ) (ρ : ℕ → ℝ) (α β : ℝ) (h : ℕ) : Set ℕ :=
  {n | (∃ j, Primary q ρ α j ∧ (n = q j ∨ n = q j + h)) ∨ Regular q ρ α β n}

end
end Erdos332.Returns
