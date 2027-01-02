import OvThreshold
import OvOpen
import OvDiagonal

/-! A sufficient condition for the main FC statement. The two
applications below impose no spacing condition on the input. -/
namespace Erdos332
open Overlap
set_option autoImplicit false

def erdos_332.answer (A : Set ℕ) : Prop := Overlap.test A 2

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) :=
  Overlap.valid

theorem overlap_answer_islands {A : Set ℕ} (s j : ℕ → ℕ)
    (hs : ∀ n, n ≤ s n) (ha : ∀ n, s n ∈ A)
    (hb : ∀ n, s n + j n ∈ A)
    (hj : ∀ d : ℕ, 0 < d → ∀ N, ∃ n ≥ N, j n = d) : erdos_332.answer A :=
  test_of_passes (raise (islands s j hs ha hb hj) (by norm_num : (1:ℝ) ≤ 2))

theorem overlap_answer_odd {A : Set ℕ} (h : ∀ d : ℕ, d%2 = 1 → (d:ℤ) ∈ D_A A) :
    erdos_332.answer A := test_of_passes (odd_coverage h)

theorem overlap_answer_form :
    Reach.simple {x : Tape | erdos_332.answer (ones x)} := gdelta 2

end Erdos332
