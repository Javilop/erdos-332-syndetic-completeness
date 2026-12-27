import PowerAP
import PowerCross
import PowerWave
import Exclusion332

/-! No subsequence in the entire two-branch family can satisfy the previous
bounded-rise test. The progression test fails on every subset too. -/
namespace Erdos332.Power
open Set Rise.Separation
open scoped Classical
set_option autoImplicit false
variable {k : ℕ} {β : ℝ} {A : Set ℕ}

private lemma far {f : ℕ → ℕ} (h : ∀ {i j : ℕ}, i < j → f i + i ≤ f j)
    (H : ℕ) {x y : ℕ} (hx : x ∈ range f) (hy : y ∈ range f)
    (lo : f (H+1) < x) (lt : x < y) : x + H < y := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  have hi : H+1 ≤ i := le_of_not_gt fun h' => by have := h h'; omega
  have hij : i < j := by
    rcases lt_trichotomy i j with l|e|g
    · exact l
    · subst j; omega
    · have := h g; omega
  have := h hij
  omega

theorem late_triples (hk : 2 ≤ k) (hb : 1 ≤ β) (H : ℕ) :
    ∃ B, ∀ x ∈ family k β, ∀ y ∈ family k β, ∀ z ∈ family k β,
      B ≤ x → x < y → y < z → x + H < z := by
  let f := fun m : ℕ => m^k
  let g := fun n : ℕ => ⌊(β*n)^k⌋₊
  let B := f (H+1) + g (H+1) + 1
  have hf {x y : ℕ} (h : x ∈ range f) (l : y ∈ range f) (r : B ≤ x)
      (u : x < y) : x+H < y :=
    far (plain_growth hk) H h l (by unfold B f g at r; omega) u
  have hg {x y : ℕ} (h : x ∈ range g) (l : y ∈ range g) (r : B ≤ x)
      (u : x < y) : x+H < y :=
    far (coarse_growth hk hb) H h l (by unfold B f g at r; omega) u
  refine ⟨B,fun x hx y hy z hz h0 h1 h2 => ?_⟩
  have h3 := h0.trans h1.le
  have h4 := h1.trans h2
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hz with hz|hz
  · have := hf hx hy h0 h1; omega
  · have := hf hx hy h0 h1; omega
  · exact hf hx hz h0 h4
  · have := hg hy hz h3 h2; omega
  · have := hf hy hz h3 h2; omega
  · exact hg hx hz h0 h4
  · have := hg hx hy h0 h1; omega
  · have := hg hx hy h0 h1; omega

theorem outside_rise (hk : 2 ≤ k) (hb : 1 ≤ β) (ha : A ⊆ family k β) :
    ¬ Rise.riseCondition A := by
  rintro ⟨a,C,mono,rfl,⟨K,hK⟩,hc⟩
  obtain ⟨B,hB⟩ := late_triples hk hb (K+K+C)
  obtain ⟨i,hi,hu⟩ := hK B
  have h₁ := mono (Nat.lt_succ_self i)
  have h₂ := mono (Nat.lt_succ_self (i+1))
  have h₃ := hB _ (ha (mem_range_self i)) _ (ha (mem_range_self (i+1))) _
    (ha (mem_range_self (i+1+1))) (hi.trans (mono.id_le i)) h₁ h₂
  have h₄ := hc i
  unfold Rise.gap at hu h₄
  omega

theorem outside_progression (hk : 3 ≤ k) (hb : 1 ≤ β) (ha : A ⊆ family k β) :
    ¬ Reference.sufficientCondition A := by
  apply excluded_of_short
  intro C K hc hK
  obtain ⟨M,hM⟩ := short_ap_cube hk hb C K hc hK
  refine ⟨M,fun d L z hd hL h => hM d L z hd hL ?_⟩
  intro i hi hu
  obtain ⟨a,h₁,h₂⟩ := h i hi hu
  exact ⟨a,ha h₁,h₂⟩

theorem separated_wave (hk : 3 ≤ k) :
    ∃ u : ℝ, 1 ≤ u ∧ nonIntegral k u ∧
      Staircase.Bound (family k u) 2 ∧ ¬ Staircase.Bound (family k u) 1 ∧
      BanachZero (family k u) ∧
      (∀ B ⊆ family k u, ¬ Rise.riseCondition B ∧ ¬ Reference.sufficientCondition B) ∧
      StrictMono (spread k) ∧
      ∀ i j : ℕ, i < j → (↑(spread k j) - ↑(spread k i) : ℤ) ∉ D_A (family k u) := by
  obtain ⟨hb,hi,_⟩ := realize hk wave wave_ok
  exact ⟨_,hb,hi,(wave_sharp hk).1,(wave_sharp hk).2,power_banach hk hb,
    fun _ h => ⟨outside_rise (by omega) hb h,outside_progression hk hb h⟩,
    spread_strict (by omega),fun _ _ h => wave_avoids hk h⟩

end Erdos332.Power
