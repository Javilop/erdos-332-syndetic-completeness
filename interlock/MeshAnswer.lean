import MeshLattice
import MeshRealize
import MeshDensity
import MeshLocal

/-! Proposed sufficient condition for the main Formal Conjectures question.
The signature is checked against the pinned file by the replay script. -/
namespace Erdos332
open Interlock
set_option autoImplicit false

def erdos_332.answer (A : Set ℕ) : Prop := Interlock.Test A

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) :=
  Test.sufficient

theorem from_density {A : Set ℕ} (h : Positive A) : erdos_332.answer A := h.test

theorem not_a_spectrum_test {A : Set ℕ} (h : erdos_332.answer A) :
    ∃ B, D_A B = D_A A ∧ ¬ erdos_332.answer B := beyond_D h

theorem on_grids {C : ℕ} (hc : 0 < C) :
    erdos_332.answer (lattice C) ∧ ∀ w, Width (lattice C) w ↔ C ≤ w :=
  ⟨⟨C,hc,(lattice_pass hc).grow⟩,lattice_exact hc⟩

theorem from_rows {A : Set ℕ} {k : ℕ} {i g : ℕ → ℕ} (h : Series k A i g) :
    erdos_332.answer A ∧ Width A (k+2) :=
  ⟨⟨k+2,by omega,h.grow⟩,h.width⟩

end Erdos332
