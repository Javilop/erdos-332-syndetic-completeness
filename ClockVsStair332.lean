import ClockBarrier332
import Recover332

/-! # Exact comparison with the staircase guarantee

This optional bridge uses the same formula as Recover332.recover. It
strengthens impossibility to a prescribed sparse class of inputs.
-/

noncomputable section
namespace Erdos332.Clock
open Set
open scoped Classical
set_option autoImplicit false

open Erdos332.Staircase

/-- No machine with a finite state set can match the liminf cuts of
the staircase score, even on sparse inputs obeying any prescribed
unbounded monotone counting budget. -/
theorem no_sparse_match {S : Type} [Finite S] (T : Step S) (s : S)
    (o : ℕ → S → Bool → ℕ) {b : ℕ → ℕ} (hb : Grows b)
    (g : ℕ → ℕ) (hg : Monotone g) (hu : ∀ M : ℕ, ∃ n, M ≤ g n) :
    ¬∀ w ∈ budget g, BanachZero (ones w) → ∀ C,
      lowAt T s o w C ↔ ∀ N, ∃ n ≥ N, score w b n ≤ C := by
  intro h
  obtain ⟨u,v,hu₁,hv₁,hu₂,hv₂,hu₃,hv₃,he⟩ :=
    indistinguishable T (fun C n st bit => o n st bit ≤ C) s g hg hu
  obtain ⟨C,hC⟩ := gaps_cofinite hu₃
  have yes := (h u hu₁ hu₂ C).mpr ((recover u b hb C).mpr hC)
  have no := (recover v b hb C).mp ((h v hv₁ hv₂ C).mp ((he C).mp yes))
  have hgaps : HasBoundedGaps (D_A (ones v)) := ⟨C,no⟩
  rw [hv₃] at hgaps
  exact gaps_fails hgaps

end Erdos332.Clock
