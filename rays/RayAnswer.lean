import RayMenu

/-! A proposed sufficient condition for the main question. It is not necessary.
Compile separately from the other candidates for the same FC answer slot. -/

namespace Erdos332
open Rays
set_option autoImplicit false

def erdos_332.answer (A : Set ℕ) : Prop :=
  passes A (menu geometric)

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) :=
  bounded

theorem ray_answer_squares {α : ℝ} (ha : small α) (ha1 : 1 ≤ α) :
    erdos_332.answer (squares α) := (menu_square geometric ha ha1).passes

theorem ray_answer_islands {α : ℝ} (ha : 0 ≤ α)
    (hy : twoBits geometric (islands geometric α)) :
    erdos_332.answer (islands geometric α) := (menu_island geometric_sep ha hy).passes

theorem ray_answer_strict :
    (∃ U : ℕ → Set Tape, (∀ h, IsOpen (U h)) ∧
        {x : Tape | erdos_332.answer (ones x)} = ⋂ h, U h) ∧
    ¬ (∃ U : ℕ → Set Tape, (∀ h, IsOpen (U h)) ∧ locus = ⋂ h, U h) :=
  strict_drop (menu geometric)

end Erdos332
