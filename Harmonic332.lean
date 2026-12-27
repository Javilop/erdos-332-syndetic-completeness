import Frequency332
import Mathlib.Analysis.PSeries

/-!
# The threshold persists under harmonic divergence and near-linear counts

The only analytic ingredient is Cauchy condensation. Series exclude index 0,
the unique zero entry of the constructed sequences.
-/

namespace Erdos332.Rise.Scheduled

open Set Filter

theorem harmonic {a : ℕ → ℕ} (ha : StrictMono a) (h : ∃ J, ∀ k ≥ J, a (2^k) ≤ 2^k * k) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, (1 : ℝ) / a (i+1)) atTop atTop := by
  obtain ⟨J,hJ⟩ := h
  let v : ℕ → ℝ := fun n => 1 / (a n : ℝ)
  have hv : ∀ i, 0 ≤ v i := fun i => by unfold v; positivity
  have hm : ∀ ⦃m n⦄, 0 < m → m ≤ n → v n ≤ v m := by
    intro m n hm hmn
    apply one_div_le_one_div_of_le
    · exact_mod_cast hm.trans_le (ha.id_le m)
    · exact_mod_cast ha.monotone hmn
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => hv (i+1))).mp
  intro hs
  have hs' : Summable v := (summable_nat_add_iff (f := v) 1).mp hs
  have hc := (summable_condensed_iff_of_nonneg hv hm).mpr hs'
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (J+1)).mp
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ ((summable_nat_add_iff (J+1)).mpr hc)
  intro n
  let k := n + (J+1)
  have hk : 0 < k := by unfold k; omega
  have hy : 0 < a (2^k) := (Nat.pow_pos (by decide : 0 < 2)).trans_le (ha.id_le _)
  change 1 / (k : ℝ) ≤ 2^k * (1 / (a (2^k) : ℝ))
  rw [← mul_div_assoc, mul_one]
  rw [div_le_div_iff₀ (by exact_mod_cast hk) (by exact_mod_cast hy), one_mul]
  exact_mod_cast hJ k (by unfold k; omega)

theorem frequent_counterexample {f g : ℕ → ℕ} (hf : Monotone f) (hu : Unbounded f)
    (hg : Monotone g) (hG : Unbounded g) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ a 0 = 0 ∧ control f a ∧ returns a ∧
      BanachZero (range a) ∧ ¬ HasBoundedGaps (D_A (range a)) ∧
      (∃ B, ∀ N ≥ B, N < (range a ∩ Icc 1 N).ncard * g N) ∧
      Tendsto (fun n => ∑ i ∈ Finset.range n, (1 : ℝ) / a (i+1)) atTop atTop := by
  obtain ⟨a,ha,h₀,hl,hr,hd,hn,hc,h⟩ := counterexample hf hu hg hG
  exact ⟨a,ha,h₀,hl,hr,hd,hn,hc,harmonic ha h⟩

/-- For *each* prescribed diverging nondecreasing gauge g, allowing any
unbounded monotone f already destroys the universal conclusion on this class. -/
theorem frequent_threshold {f g : ℕ → ℕ} (hf : Monotone f) (hg : Monotone g) (hG : Unbounded g) :
    (∃ C : ℕ, ∀ i, f i ≤ C) ↔
      ∀ a : ℕ → ℕ, StrictMono a → a 0 = 0 → control f a → BanachZero (range a) →
        (∃ B, ∀ N ≥ B, N < (range a ∩ Icc 1 N).ncard * g N) →
        Tendsto (fun n => ∑ i ∈ Finset.range n, (1 : ℝ) / a (i+1)) atTop atTop →
        (HasBoundedGaps (D_A (range a)) ↔ returns a) := by
  constructor
  · intro h a ha _ hl hd _ _
    exact (threshold hf).mp h a ha hl hd
  · intro h
    by_contra hb
    have hu : Unbounded f := by
      intro M
      by_contra hno
      exact hb ⟨M, fun i => le_of_not_ge fun hi => hno ⟨i,hi⟩⟩
    obtain ⟨a,ha,h₀,hl,hr,hd,hn,hc,hs⟩ := frequent_counterexample hf hu hg hG
    exact hn ((h a ha h₀ hl hd hc hs).mpr hr)

/-- The extra counting and divergence conditions also hold on the positive
side with constant allowance one and unbounded gaps. -/
theorem frequent_positive {g : ℕ → ℕ} (hg : Monotone g) (hG : Unbounded g) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ a 0 = 0 ∧ control (fun _ => 1) a ∧ returns a ∧
      BanachZero (range a) ∧ Unbounded (gap a) ∧ D_A (range a) = univ ∧
      (∃ B, ∀ N ≥ B, N < (range a ∩ Icc 1 N).ncard * g N) ∧
      Tendsto (fun n => ∑ i ∈ Finset.range n, (1 : ℝ) / a (i+1)) atTop atTop := by
  let u := fun i : ℕ => i+1
  let w := schedule u g
  let a := sequence w u
  have hw : grows w := grows_schedule u hg hG
  have hu : StrictMono u := fun _ _ h => Nat.succ_lt_succ h
  have hp : ∀ i, 0 < u i := fun i => Nat.succ_pos _
  have ha : StrictMono a := increasing w hp
  have hall (m N : ℕ) : ∃ i ≥ N, gap a i = m+1 := by
    obtain ⟨K,hK⟩ := hw m
    let k := max K N
    have h : N ≤ start w k := (le_max_right K N).trans ((start_mono w).id_le _)
    refine ⟨start w k + m, h.trans (Nat.le_add_right _ _), ?_⟩
    change gap (sequence w u) _ = _
    rw [gap_eq, offset w (hK k (le_max_left _ _))]
  refine ⟨a, ha, rfl, controlled w hu (fun _ => le_rfl), returning w u, sparse w hw hu hp,
    fun m => ?_, ?_, frequent hg hG ha rfl (safe hu hg), harmonic ha ⟨u 0, dyadic hg rfl (safe hu hg)⟩⟩
  · obtain ⟨i,_,h⟩ := hall m 0
    exact ⟨i,by omega⟩
  · apply Set.eq_univ_of_forall
    intro d
    apply (mem_iff _ _).mpr
    intro N
    by_cases hz : d = 0
    · exact ⟨a N,a N,mem_range_self _,mem_range_self _,ha.id_le _,ha.id_le _,by omega⟩
    obtain ⟨i,hi,hg⟩ := hall (d.natAbs-1) N
    unfold gap at hg
    have h1 := hi.trans (ha.id_le i)
    have h2 := h1.trans (ha.monotone (Nat.le_succ i))
    by_cases hs : 0 < d
    · exact ⟨a (i+1),a i,mem_range_self _,mem_range_self _,h2,h1,by omega⟩
    · exact ⟨a i,a (i+1),mem_range_self _,mem_range_self _,h1,h2,by omega⟩

end Erdos332.Rise.Scheduled
