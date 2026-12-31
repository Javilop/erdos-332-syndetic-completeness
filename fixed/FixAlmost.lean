import FixRisk

/-! Simultaneous exactness at every rational threshold, almost surely,
under each probability law with the stated effective positive events. -/
namespace Erdos332.Quota.Law.Fixed
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Set ℕ}

theorem eventual_hit (hl : positiveLaw μ X) (m : ℕ) :
    ∀ᵐ w ∂μ, target (X w) m → lower (tape (X w)) m := by
  obtain ⟨K,hK⟩ := loss_event hl m
  let V (t : ℕ) := qualified X m \ insured X m (t+K)
  have he : (∑' t, μ (V t)) ≤ ∑' t : ℕ, (2⁻¹ : ℝ≥0∞)^t := by
    refine tsum_le_tsum (fun t => le_trans (hK (t+K) (by omega)) ?_)
    exact pow_le_pow_of_le_one (by simp) (by simp) (by omega)
  rw [ENNReal.tsum_geometric_two] at he
  have hh : (∑' t, μ (V t)) ≠ ∞ := ne_top_of_le_ne_top (by simp) he
  apply (ae_eventually_notMem hh).mono
  intro w hw ht
  obtain ⟨S,hS⟩ := eventually_atTop.mp hw
  refine ⟨S+K,fun t h => ?_⟩
  have hx := hS (t-K) (by omega)
  unfold V at hx
  rw [Nat.sub_add_cancel (by omega : K ≤ t)] at hx
  exact of_not_not fun h' => hx ⟨ht,h'⟩

theorem almost_every (hl : positiveLaw μ X) :
    ∀ᵐ w ∂μ, ∀ m : ℕ, (lower (tape (X w)) m ↔ target (X w) m) ∧
                        (upper (tape (X w)) m ↔ target (X w) m) := by
  apply ae_all_iff.mpr
  intro m
  apply (eventual_hit hl m).mono
  intro w hw
  have hh (h : upper (tape (X w)) m) : target (X w) m :=
    ⟨upper_infinite (tape_reads _) h,fun hm => upper_bound (tape_reads _) hm h⟩
  exact ⟨⟨fun h => hh (upper_of_lower h),hw⟩,hh,fun h => upper_of_lower (hw h)⟩

theorem probability_criterion (hl : positiveLaw μ X) :
    ∀ᵐ w ∂μ, erdos_332.answer (X w) ↔ HasBoundedGaps (D_A (X w)) := by
  apply (almost_every hl).mono
  intro w hw
  refine ⟨erdos_332 _,?_⟩
  rintro ⟨m,hm,hd⟩
  exact ⟨m,hm,(hw m).1.mpr (exact_target hd)⟩

end Erdos332.Quota.Law.Fixed
