import PowerSeparation
import PowerMinimum

/-! The hard compact family has the same asymptotic minimum throughout,
together with uniform exclusions of the preceding sufficient conditions. -/
noncomputable section
namespace Erdos332.Power
open Set
open scoped Classical
set_option autoImplicit false

def Critical (k : ℕ) (u : ℝ) : Prop :=
  lowerCut k u 1 ∧ arbitrarilyNear k u 1 ∧
  BanachZero (family k u) ∧
  (∀ B ⊆ family k u, ¬ Rise.riseCondition B ∧
    ¬ Rise.Separation.Reference.sufficientCondition B)

variable {k : ℕ}

theorem uniformly_critical (hk : 3 ≤ k) (x : MatrixBits) :
    Critical k (parameter k x) := by
  have hb := (spec hk x).1
  have ha := stream_admissible k x
  refine ⟨lower_of_no_smaller hk ha ?_, (near_iff hk ha _).mpr ⟨1,le_rfl,stream_one k x⟩,
    power_banach hk hb,fun _ h => ⟨outside_rise (by omega) hb h,outside_progression hk hb h⟩⟩
  intro a hl h
  obtain ⟨i,_,e⟩ := h 0
  have := (ha i).1
  omega

theorem critical_complete (hk : 3 ≤ k) :
    ∃ C : Set ℝ, IsCompact C ∧ IsClosed C ∧
      (∀ u ∈ C, 1 ≤ u ∧ nonIntegral k u ∧ Critical k u ∧
        (∀ n : ℕ, (↑(n^k : ℕ) : ℤ) ∈ D_A (family k u)) ∧
        (∀ i j : ℕ, i < j → (spread k j : ℤ) - spread k i ∉ D_A (family k u))) ∧
      (∀ P : Set Tape, SigmaThree P → ∃ b : Tape → ℝ,
        Continuous b ∧ range b ⊆ C ∧ Continuous (fun x => familyTape k (b x)) ∧
        ∀ x, (HasBoundedGaps (D_A (family k (b x))) ↔ x ∈ P) ∧
          (x ∉ P → D_A (family k (b x)) =
            {z : ℤ | z = 0 ∨ ∃ t : ℕ, 1 ≤ t ∧ z.natAbs = t^k})) := by
  have cp := parameter_continuous hk
  refine ⟨range (parameter k),isCompact_range cp,(isCompact_range cp).isClosed,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨(spec hk x).1,(spec hk x).2.1,uniformly_critical hk x,always_present hk x,fun _ _ h => avoids hk x h⟩
  intro P hp
  obtain ⟨f,hf,h⟩ := universal hp (fun _ => 0)
  refine ⟨parameter k ∘ f,cp.comp hf,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨f x,rfl⟩
  · exact continuous_familyTape (by omega) (cp.comp hf)
      (fun x => (spec hk (f x)).1) (fun x => (spec hk (f x)).2.1)
  · intro x
    change (HasBoundedGaps (D_A (branches k (f x))) ↔ x ∈ P) ∧
      (x ∉ P → D_A (branches k (f x)) = _)
    rw [(spec hk (f x)).2.2]
    exact ⟨(stream_iff (by omega) (f x)).trans (h x).1,
      fun hx => stream_negative (by omega) ((h x).1.not.mpr hx)⟩

end Erdos332.Power
