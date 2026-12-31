import FixLaw

/-! A dyadic quantile argument. Only the finite positive events are
submitted to the semidecision procedure. The threshold used in the proof
is not an input to the schedule. -/
namespace Erdos332.Quota.Law.Fixed
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

theorem dyadic {x : ℝ} (t : ℕ) (h : 1 < (tickets t : ℝ)*x) (hx : x ≤ 1) :
    ∃ j ≤ tickets t, (j : ℝ) < (tickets t : ℝ)*x ∧ (tickets t : ℝ)*x ≤ (j : ℝ)+1 := by
  let v := (tickets t : ℝ)*x-1
  have hn : 0 ≤ v := sub_nonneg.mpr h.le
  have hi := Nat.ceil_lt_add_one hn
  have hv := Nat.le_ceil v
  have hw := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) (tickets t))
  refine ⟨⌈v⌉₊,?_,?_,?_⟩
  · have hh : (⌈v⌉₊ : ℝ) ≤ (tickets t : ℝ) := by unfold v at *;linarith
    exact_mod_cast hh
  · unfold v at *
    linarith
  unfold v at *
  linarith

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → Set ℕ} {m t : ℕ}

def insured (X : Ω → Set ℕ) (m t : ℕ) := {w | hit (tape (X w)) m t}
def qualified (X : Ω → Set ℕ) (m : ℕ) := {w | target (X w) m}

omit [MeasurableSpace Ω] in
theorem issued_covers {y : ℕ} (h : ∀ c ≤ y, issued t c) :
    event X (menu m t y) ⊆ insured X m t := by
  intro w hw
  obtain ⟨c,hc,hh⟩ := menu_success (A := X w) hw
  exact ⟨c,h _ hc,hh⟩

theorem loss_finite (hl : positiveLaw μ X)
    (ht : ∀ j ≤ tickets t, (∃ z, exceeds μ X (t,j,menu m t z)) →
      ∃ y, exceeds μ X (t,j,menu m t y) ∧ ∀ c ≤ y, issued t c) (z : ℕ) :
    (tickets t : ℝ) * μ.real (event X (menu m t z) \ insured X m t) ≤ 1 := by
  let P (i : ℕ) := event X (menu m t i)
  have hh {i j : ℕ} (hij : i ≤ j) : P i ⊆ P j :=
    fun w hw => menu_mono (A := X w) hij hw
  have hp := Nat.cast_nonneg (α := ℝ) (tickets t)
  by_cases hk : (tickets t : ℝ) * μ.real (P z) ≤ 1
  · exact le_trans (mul_le_mul_of_nonneg_left
      (measureReal_mono (μ := μ) Set.sdiff_subset) hp) hk
  obtain ⟨j,hj,hj',hu⟩ := dyadic t (lt_of_not_ge hk) measureReal_le_one
  obtain ⟨y,hy,hs⟩ := ht j hj ⟨z,hj'⟩
  have hsub : P y ⊆ insured X m t := issued_covers hs
  rcases le_total z y with hzy|hyz
  · have he : event X (menu m t z) \ insured X m t = ∅ :=
      Set.sdiff_eq_empty.mpr ((hh hzy).trans hsub)
    simp [he]
  have hle : P z \ insured X m t ⊆ P z \ P y :=
    fun _ hw => ⟨hw.1,fun h => hw.2 (hsub h)⟩
  apply le_trans (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hle) hp)
  rw [measureReal_sdiff (hh hyz) (measurable_event hl.1 _),mul_sub]
  change (j : ℝ) < (tickets t : ℝ)*μ.real (P y) at hy
  linarith

theorem loss_event (hl : positiveLaw μ X) (m : ℕ) :
    ∃ K : ℕ, ∀ t ≥ K, μ (qualified X m \ insured X m t) ≤ (2⁻¹ : ℝ≥0∞)^t := by
  obtain ⟨K,hK⟩ := insurer hl m
  refine ⟨K,?_⟩
  intro t ht
  let V (z : ℕ) := event X (menu m t z) \ insured X m t
  have hm : Monotone V :=
    fun _ _ h w hw => ⟨menu_mono (A := X w) h hw.1,hw.2⟩
  have hs : qualified X m \ insured X m t ⊆ ⋃ z, V z := by
    intro w hw
    obtain ⟨z,hz⟩ := menu_exists (t := t) (A := X w) hw.1
    exact Set.mem_iUnion.mpr ⟨z,hz,hw.2⟩
  apply le_trans (measure_mono hs)
  rw [hm.measure_iUnion]
  apply iSup_le
  intro z
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) (by finiteness)).mp
  have h := loss_finite hl (hK t ht) z
  change (tickets t : ℝ) * (μ (V z)).toReal ≤ 1 at h
  simp only [tickets,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat,inv_pow,← one_div,
    le_div_iff₀ (by positivity),mul_comm]
  exact h

end Erdos332.Quota.Law.Fixed
