import Exclusion332

/-! A single example with bounded upward jumps, zero upper Banach density,
all signed differences recurrent, and no overlapping-progression certificate
as defined in the pinned Formal Conjectures variant. -/

namespace Erdos332.Rise.Separation

open Set

theorem separated :
    ∃ a : ℕ → ℕ, StrictMono a ∧ control (fun _ => 1) a ∧ returns a ∧
      BanachZero (range a) ∧ Unbounded (gap a) ∧ D_A (range a) = univ ∧
      riseCondition (range a) ∧ ¬ Reference.sufficientCondition (range a) := by
  obtain ⟨ha,hc,hr,hd,hu,he⟩ := concrete_witness
  exact ⟨seq,ha,hc,hr,hd,hu,he,⟨seq,1,ha,rfl,hr,hc⟩,excluded⟩

end Erdos332.Rise.Separation
