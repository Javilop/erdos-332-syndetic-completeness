import PowerExclude
import PowerCrossContinuity

noncomputable section
namespace Erdos332.Power
open Set Filter Topology
open Node

variable {X : Type*} [TopologicalSpace X] {k : ℕ} {d : X → ℕ → ℕ}

lemma state_local (k : ℕ) (hc : Continuous d) (x : X) (i : ℕ) :
    ∀ᶠ y in 𝓝 x, state k (d y) i = state k (d x) i := by
  induction i with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ i ih =>
    have H := ((continuous_apply i).comp hc).isOpen_preimage _ (isOpen_discrete {d x i})
    have he : ∀ᶠ y in 𝓝 x, d y i = d x i := H.eventually_mem (x := x) (show d x i = d x i from rfl)
    exact (ih.and he).mono fun y e => by rw [state,state,e.1,e.2]

lemma narrow {r : Node} {i : ℕ} (h : r.Good k i) {ε : ℝ} (he : 0 < ε)
    (hi : 1 < ε*r.q) : r.upper - r.lower < ε := by
  have hv : (1:ℝ) ≤ r.v := by exact_mod_cast h.aux
  have hv0 : (0:ℝ) < r.v := by linarith
  have hq : (0:ℝ) < r.q := by exact_mod_cast h.pos
  have d0 : (r.u:ℝ)*r.q = (r.p:ℝ)*r.v+1 := by exact_mod_cast h.det
  have H := mul_le_mul_of_nonneg_right hv (mul_pos he hq).le
  unfold Node.upper Node.lower
  rw [div_sub_div _ _ hv0.ne' hq.ne',div_lt_iff₀ (mul_pos hv0 hq)]
  linarith

theorem continuous_beta (hk : 3 ≤ k) (hc : Continuous d) (hd : ∀ x, admissible (d x)) :
    Continuous (fun x => beta k (d x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨i,hi⟩ := exists_nat_gt ε⁻¹
  have hq : (i:ℝ) ≤ (state k (d x) i).q := by
    exact_mod_cast (Nat.le_succ i).trans (state_big hk (hd x) i)
  have he' : 1 < ε * (state k (d x) i).q :=
    by rw [mul_comm]; exact (inv_lt_iff_one_lt_mul₀ he).mp (hi.trans_le hq)
  have width := narrow (state_good hk (hd x) i) he he'
  have ⟨a,b⟩ := contained hk (hd x) i
  apply (state_local k hc x i).mono
  intro y ey
  have by' := contained hk (hd y) i
  rw [ey] at by'
  obtain ⟨c,f⟩ := by'
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem realize (hk : 3 ≤ k) (d : ℕ → ℕ) (hd : admissible d) :
    1 ≤ beta k d ∧ nonIntegral k (beta k d) ∧ D_A (family k (beta k d)) = hull k d :=
  ⟨one_beta hk hd, non_integral hk hd,
    sound_of_crossSpec (by omega) (one_beta hk hd) (encoded hk hd)⟩

end Erdos332.Power
