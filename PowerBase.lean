import Results
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Two integer power branches in Erdős 332. -/
noncomputable section
namespace Erdos332.Power
open Set
open scoped Classical

def family (k : ℕ) (β : ℝ) : Set ℕ :=
  (range fun m : ℕ => m ^ k) ∪ (range fun n : ℕ => ⌊(β * n) ^ k⌋₊)

def admissible (d : ℕ → ℕ) : Prop := ∀ i, 1 ≤ d i ∧ d i ≤ i+1

def returns (d : ℕ → ℕ) (a : ℕ) : Prop := ∀ N, ∃ i ≥ N, d i = a

def hull (k : ℕ) (d : ℕ → ℕ) : Set ℤ :=
  {z | z = 0 ∨ ∃ t a : ℕ, 1 ≤ t ∧ returns d a ∧ z.natAbs = t^k * a}

def sound (k : ℕ) (β : ℝ) (d : ℕ → ℕ) : Prop :=
  D_A (family k β) = hull k d

def labels (d : ℕ → ℕ) := {a : ℕ | returns d a}

end Erdos332.Power
