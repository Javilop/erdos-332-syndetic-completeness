import PowerBase
/-! An interval of length J³ contains at most 2J points of the union.
This is uniform in the centre and the parameter. -/
namespace Erdos332.Power
open Set
open scoped Classical
set_option autoImplicit false
variable {k : ℕ} {β : ℝ}

lemma width_pow (hk : 3 ≤ k) (hb : 1 ≤ β) {m n J : ℕ} (hj : 0 < J)
    (h : m + J ≤ n) : ⌊(β*m)^k⌋₊ + J^3 ≤ ⌊(β*n)^k⌋₊ := by
  have hb₀ : 0 ≤ β := by linarith
  have ha : 0 ≤ β * (m:ℝ) := by positivity
  have hr : (m:ℝ) + J ≤ n := by exact_mod_cast h
  have hj' : 1 ≤ (J:ℝ) := by exact_mod_cast hj
  have hn : β*(m:ℝ) + J ≤ β*n := by
    have := mul_le_mul_of_nonneg_left hr hb₀
    nlinarith
  have h₁ : (β*m)^(k-1) ≤ (β*n)^(k-1) :=
    pow_le_pow_left₀ ha (by linarith) _
  have h₂ : (J:ℝ)^2 ≤ (β*n)^(k-1) :=
    (pow_le_pow_left₀ (by positivity) (show (J:ℝ) ≤ β*n by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  rw [← Nat.floor_add_natCast (pow_nonneg ha k) (J^3)]
  apply Nat.floor_mono
  have he (r : ℝ) : r ^ k = r ^ (k-1) * r := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [he (β*m),he (β*n),Nat.cast_pow,show (J:ℝ)^3 = (J:ℝ)^2*J by ring]
  calc
    _ ≤ (β*n)^(k-1)*(β*m) + (β*n)^(k-1)*J :=
      add_le_add (mul_le_mul_of_nonneg_right h₁ ha) (mul_le_mul_of_nonneg_right h₂ (by positivity))
    _ = (β*n)^(k-1)*(β*m+J) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

lemma branch_count {f : ℕ → ℕ} {J : ℕ} (hj : 0 < J)
    (hf : ∀ {i j : ℕ}, i + J ≤ j → f i + J^3 ≤ f j)
    (z : ℕ) :
    (range f ∩ Ico z (z+J^3)).ncard ≤ J := by
  let S := range f ∩ Ico z (z+J^3)
  have ex (a : ℕ) (ha : a ∈ S) : ∃ i, f i = a := ha.1
  choose! idx hi using ex
  have hb (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) : idx a < idx b + J := by
    by_contra! h
    have hh := hf h
    rw [hi a ha,hi b hb] at hh
    have := ha.2.2
    have := hb.2.1
    omega
  have hmem : ∀ a ∈ S, idx a % J ∈ Iio J := fun _ _ => Nat.mod_lt _ hj
  have hinj : InjOn (fun a => idx a % J) S := by
    intro a ha b hbb he
    have hm : idx a ≡ idx b [MOD J] := he
    have hjj := le_antisymm (hm.le_of_lt_add (hb a ha b hbb))
      (hm.symm.le_of_lt_add (hb b hbb a ha))
    rw [← hi a ha,← hi b hbb,hjj]
  have h := ncard_le_ncard_of_injOn _ hmem hinj (finite_Iio J)
  rwa [← Finset.coe_Iio,ncard_coe_finset,Nat.card_Iio] at h

theorem cube_count (hk : 3 ≤ k) (hb : 1 ≤ β) (z : ℕ) {J : ℕ} (hj : 0 < J) :
    (family k β ∩ Ico z (z+J^3)).ncard ≤ 2*J := by
  unfold family
  rw [union_inter_distrib_right,two_mul]
  apply (ncard_union_le _ _).trans
  apply Nat.add_le_add (branch_count hj ?_ z) (branch_count hj (width_pow hk hb hj) z)
  intro i j h
  simpa only [one_mul,← Nat.cast_pow,Nat.floor_natCast] using
    (width_pow hk (by norm_num : (1:ℝ) ≤ 1) hj h)

theorem power_banach (hk : 3 ≤ k) (hb : 1 ≤ β) : BanachZero (family k β) := by
  intro K
  refine ⟨(2*K+2)^2,fun N hN z => ?_⟩
  let t := N.sqrt
  have ht : 2*K+2 ≤ t := Nat.le_sqrt.mpr (by rw [← sq]; exact hN)
  have h₀ : t*t ≤ N := Nat.sqrt_le _
  have h₁ : N < (t+1)*(t+1) := Nat.lt_succ_sqrt _
  have h₂ : N ≤ (t+1)^3 :=
    h₁.le.trans (by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
  have sub : family k β ∩ Ico z (z+N) ⊆ family k β ∩ Ico z (z+(t+1)^3) :=
    inter_subset_inter_right _ (Ico_subset_Ico_right (by omega))
  have hc := (ncard_le_ncard sub ((finite_Ico _ _).inter_of_right _)).trans
    (cube_count hk hb z (Nat.succ_pos t))
  apply (Nat.mul_le_mul_left K hc).trans
  apply le_trans _ h₀
  nlinarith

end Erdos332.Power
