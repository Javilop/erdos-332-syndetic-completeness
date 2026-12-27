import PowerCross
import Mathlib.Topology.Instances.Real.Lemmas

/-! Continuity of the **whole** union of the two branches. At coordinate i,
only the first i+1 indices of the variable branch can contribute, and its
zeroth value is constant. -/

noncomputable section
namespace Erdos332.Power

open Set Filter Topology
open scoped Classical
set_option autoImplicit false

def familyTape (k : ℕ) (u : ℝ) : Tape := fun n => decide (n ∈ family k u)

theorem ones_familyTape (k : ℕ) (u : ℝ) : ones (familyTape k u) = family k u := by
  ext i
  simp [ones,familyTape]

private theorem index_le {k : ℕ} (hk : k ≠ 0) {u : ℝ} (hu : 1 ≤ u) (n : ℕ) :
    n ≤ ⌊(u*n)^k⌋₊ := by
  apply Nat.le_floor
  have hn : (n:ℝ) ≤ u*n := by nlinarith
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) hn k
  exact le_trans (by exact_mod_cast Nat.le_self_pow hk n : (n:ℝ) ≤ (n:ℝ)^k) hp

variable {X : Type*} [TopologicalSpace X] {k : ℕ} {β : X → ℝ}

private theorem stable_floor (hc : Continuous β) (hb : ∀ x, 1 ≤ β x)
    (hi : ∀ x, nonIntegral k (β x)) (x : X) (n : ℕ) :
    ∀ᶠ y in 𝓝 x, ⌊(β y*n)^k⌋₊ = ⌊(β x*n)^k⌋₊ := by
  by_cases hn : n = 0
  · simp [hn]
  let f : X → ℝ := fun y => (β y*n)^k
  have hf : ContinuousAt f x := ((hc.mul_const (n:ℝ)).pow k).continuousAt
  have hp (y : X) : 0 ≤ f y :=
    pow_nonneg (mul_nonneg (by linarith [hb y]) (Nat.cast_nonneg _)) _
  have hlo : (⌊f x⌋₊:ℝ) < f x :=
    lt_of_le_of_ne (Nat.floor_le (hp x)) (hi x n (by omega) _).symm
  have he : ∀ᶠ y in 𝓝 x, f y ∈ Ioo (⌊f x⌋₊:ℝ) (⌊f x⌋₊+1) :=
    hf (Ioo_mem_nhds hlo (Nat.lt_floor_add_one (f x)))
  exact he.mono (fun y hy => (Nat.floor_eq_iff (hp y)).mpr ⟨hy.1.le,hy.2⟩)

theorem continuous_familyTape (hk : k ≠ 0) (hc : Continuous β)
    (hb : ∀ x, 1 ≤ β x) (hi : ∀ x, nonIntegral k (β x)) :
    Continuous (fun x => familyTape k (β x)) := by
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (continuousAt_const (y := familyTape k (β x) i)).congr_of_eventuallyEq
  have stable : ∀ᶠ y in 𝓝 x, ∀ n ∈ Iic i, ⌊(β y*n)^k⌋₊ = ⌊(β x*n)^k⌋₊ :=
    (eventually_all_finite (finite_Iic i)).mpr (fun n _ => stable_floor hc hb hi x n)
  apply stable.mono
  intro y hy
  have he : i ∈ family k (β y) ↔ i ∈ family k (β x) := by
    constructor
    · rintro (h|⟨n,hn⟩)
      · exact Or.inl h
      · have hn' : n ≤ i := (index_le hk (hb y) n).trans hn.le
        exact Or.inr ⟨n,(hy n hn').symm.trans hn⟩
    · rintro (h|⟨n,hn⟩)
      · exact Or.inl h
      · have hn' : n ≤ i := (index_le hk (hb x) n).trans hn.le
        exact Or.inr ⟨n,(hy n hn').trans hn⟩
  simp only [familyTape,he]

theorem continuous_family (k : ℕ) (hk : 3 ≤ k) {β : MatrixBits → ℝ}
    (hc : Continuous β) (hb : ∀ x, 1 ≤ β x) (hi : ∀ x, nonIntegral k (β x)) :
    ∃ F : MatrixBits → Tape, Continuous F ∧ ∀ x, ones (F x) = family k (β x) :=
  ⟨fun x => familyTape k (β x),continuous_familyTape (by omega) hc hb hi,
    fun x => ones_familyTape k (β x)⟩

end Erdos332.Power
