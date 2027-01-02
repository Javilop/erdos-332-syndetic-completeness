import OvWide4
import OvWide5

/-! At any prescribed width we can simultaneously satisfy both tests
on a set made of isolated pairs, with a gap at least this long. -/
namespace Erdos332.Overlap.Cycle
set_option autoImplicit false

theorem thin_unbounded (w : ℕ) :
    ∃ (A : Set ℕ) (z : ℤ), thin A ∧ test A 2 ∧ grid A ∧ HasBoundedGaps (D_A A) ∧
      ∀ d ∈ D_A A, z ≤ d → z+(w:ℤ) ≤ d := by
  let N := w+1
  have hn : 0 < N := by unfold N;omega
  have hz : 0 ∈ D_A (stripes N) := by
    simpa using occurs N 0 hn (by rwa [mass_diag])
  obtain ⟨A,hsub,ht,hr⟩ := thin_copy (stripes N) hz
  have ha : carries A N := fun d hp => hr d (occurs N d hn hp)
  refine ⟨A,↑(64*N),ht,all_trace N hn ha,all_grid N hn ha,grid_valid (all_grid N hn ha),?_⟩
  intro d hd hl
  by_contra! h
  apply gap N hn d hl (by unfold N at *;omega)
  apply (mem_iff _ _).mpr
  intro L
  obtain ⟨a,b,hx,hy,h₁,h₂,eq⟩ := (mem_iff _ _).mp hd L
  exact ⟨a,b,hsub hx,hsub hy,h₁,h₂,eq⟩

end Erdos332.Overlap.Cycle
