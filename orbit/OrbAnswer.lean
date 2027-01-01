import OrbScale

/-! A candidate for the main question (not the variant involving two
progressions). The answer only compares finite Boolean words. Use this
module separately from other proposed instantiations of the answer.
Acceptance as an answer to an open-ended question needs human judgment. -/

namespace Erdos332
open Orbit
set_option autoImplicit false

/-- At every resolution a finite prefix licenses a short circular word.
    Every rotated row of the circle meets its broadened row. -/
def erdos_332.answer (A : Set ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ h : ℕ, ∃ N : ℕ, prefixTest (bit A) h m N

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := by
  rintro ⟨m,hm,h⟩
  exact ⟨m,hm,(sharp A m).mp h⟩

theorem erdos_332.converse (A : Set ℕ) : HasBoundedGaps (D_A A) → erdos_332.answer A := by
  rintro ⟨m,hm,h⟩
  exact ⟨m,hm,(sharp A m).mpr h⟩

/-- No width loss. The right side displays the original integer intervals
    and infinite sets of ordered pairs, not a subsidiary bounded-gap notion. -/
theorem erdos_332.sharp (A : Set ℕ) (m : ℕ) :
    (∀ h : ℕ, ∃ N : ℕ, prefixTest (bit A) h m N) ↔
    ∀ z : ℤ, ∃ d : ℤ, Set.Infinite { (a,b) : ℕ × ℕ |
      a ∈ A ∧ b ∈ A ∧ (a : ℤ) - (b : ℤ) = d } ∧ z ≤ d ∧ d < z + (m : ℤ) :=
  Orbit.sharp A m

end Erdos332
