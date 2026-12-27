import PowerDensity

namespace Erdos332.Power
open Set
open scoped Classical
set_option autoImplicit false

private theorem indices {A : Set ℕ} {C d z : ℤ} {J : ℕ} (hd : 2*C < d) (hd' : 0 < d)
    (hlen : d*(2*(J:ℤ))+2*C < (J:ℤ)^3)
    (h : ∀ i : ℤ, 0 ≤ i → i ≤ 2*(J:ℤ) → ∃ a : ℕ, a ∈ A ∧ |(a:ℤ)-(z+d*i)| ≤ C) :
    2*J+1 ≤ (A ∩ Ico (z-C).toNat ((z-C).toNat + J^3)).ncard := by
  let S := Iio (2*J+1)
  have ex (i : ℕ) (hi : i ∈ S) :
      ∃ a : ℕ, a ∈ A ∧ z+d*(i:ℤ)-C ≤ (a:ℤ) ∧ (a:ℤ) ≤ z+d*(i:ℤ)+C := by
    obtain ⟨a,ha,hh⟩ := h i (Int.natCast_nonneg _) (by simp only [S,mem_Iio] at hi; omega)
    rw [abs_le] at hh
    exact ⟨a,ha,by omega,by omega⟩
  choose! f hf using ex
  have hm (i : ℕ) (hi : i ∈ S) :
      f i ∈ A ∩ Ico (z-C).toNat ((z-C).toNat + J^3) := by
    obtain ⟨ha,hb,hc⟩ := hf i hi
    have hl := mul_nonneg hd'.le (Int.natCast_nonneg i)
    have hu := mul_le_mul_of_nonneg_left
      (show (i:ℤ) ≤ 2*(J:ℤ) by simp only [S,mem_Iio] at hi; omega) hd'.le
    have e : ((J^3:ℕ):ℤ) = (J:ℤ)^3 := by rw [Nat.cast_pow]
    exact ⟨ha,by omega,by omega⟩
  have hlt : StrictMonoOn f S := by
    intro i hi j hj hij
    have hu := (hf i hi).2.2
    have hl := (hf j hj).2.1
    have := mul_le_mul_of_nonneg_left (show (i:ℤ)+1 ≤ j by omega) hd'.le
    rw [mul_add,mul_one] at this
    omega
  have hc := ncard_le_ncard_of_injOn f hm hlt.injOn ((finite_Ico _ _).inter_of_right _)
  simpa only [S,← Finset.coe_Iio,ncard_coe_finset,Nat.card_Iio] using hc

private theorem cubic {K C J d : ℤ} (hc : 0 ≤ C) (hk : 0 < K)
    (hJ : 6*K+2*C+1 ≤ J) (hd : d ≤ K*(2*J+1)) :
    d*(2*J)+2*C < J^3 := by
  have h1 : 1 ≤ J := by omega
  have h2 : 1 ≤ J^2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ J^2)
  have h4 : d ≤ 3*K*J := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right h4 (by omega : 0 ≤ J)
  nlinarith [mul_le_mul_of_nonneg_left h2 hc]

theorem short_ap_cube {k : ℕ} {β : ℝ} (hk : 3 ≤ k) (hb : 1 ≤ β)
    (C K : ℤ) (hc : 0 ≤ C) (hK : 0 < K) :
    ∃ M : ℤ, ∀ (d L z : ℤ), M ≤ d → 0 ≤ L →
      (∀ i : ℤ, 0 ≤ i → i ≤ L →
        ∃ a : ℕ, a ∈ family k β ∧ |(a:ℤ)-(z+d*i)| ≤ C) →
      K*L < d := by
  let R := 6*K+2*C+1
  refine ⟨max (2*C+1) (K*(2*R)),fun d L z hd hL h => ?_⟩
  obtain ⟨hd₁,hd₂⟩ := max_le_iff.mp hd
  by_contra! hfail
  let J := L.toNat/2
  have hJ : 2*(J:ℤ) ≤ L ∧ L ≤ 2*(J:ℤ)+1 := by unfold J; omega
  have hR := (mul_le_mul_iff_right₀ hK).mp (hd₂.trans hfail)
  have hlen := cubic hc hK (show 6*K+2*C+1 ≤ (J:ℤ) by unfold R at hR; omega)
    (hfail.trans (mul_le_mul_of_nonneg_left hJ.2 hK.le))
  have hi := indices (by omega : 2*C < d) (by omega) hlen (z := z) (A := family k β)
    (fun i l u => h i l (u.trans hJ.1))
  have hu := cube_count hk hb (z-C).toNat (show 0 < J by unfold R at hR; omega)
  omega

end Erdos332.Power
