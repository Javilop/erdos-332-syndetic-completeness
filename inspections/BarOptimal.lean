import BarExtreme

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! Each persistent obstruction and the full predicted width occur together. -/
open scoped Classical
variable {r R : ℕ}

theorem long_success (hr : 0 < r) (hR : allowance r ≤ R) :
    stripe (extreme r) (horizon R) R (allowance r) := by
  let m := allowance r
  let a := m * (R+1)
  let x (i : ℕ) := a*(i+1)
  have hm : 0 < m := lt_of_lt_of_le hr ((span_ge r).trans (allot r))
  have ha : R+1 ≤ a := Nat.le_mul_of_pos_left _ hm
  have hx (i : ℕ) : R < x i :=
    ha.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos i))
  have hx' (i : ℕ) : m ∣ x i := dvd_mul_of_dvd_left (Nat.dvd_mul_right m _) _
  have bound : a*R + R < horizon R := by
    have hu : a ≤ R * (R+1) := Nat.mul_le_mul_right _ hR
    have := Nat.mul_le_mul_right R hu
    have : (R+2)^3 ≤ (spanTime R+2)^3 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (span_ge R) 2) _
    unfold horizon anchor
    nlinarith [Nat.zero_le (R^2)]
  refine ⟨x,⟨fun i hi => ⟨(hx i).le,?_,Or.inr ⟨Nat.zero_lt_of_lt (hx i),hx' i⟩⟩,?_⟩,?_⟩
  · have : x i ≤ a*R := Nat.mul_le_mul_left a (show i+1 ≤ R from hi)
    omega
  · intro i j hij hj
    have hv : x i + a ≤ x j := by
      unfold x
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  intro z _
  obtain ⟨i,hi,hu,hd⟩ := multiple (u := z) hm le_rfl
  exact ⟨i,hi,hu,Or.inr ⟨by omega,Nat.dvd_add (hx' i) hd⟩⟩

theorem extreme_pass (hr : 0 < r) : simple (extreme r) := by
  intro t ht R hR
  by_cases h : t < r
  · have he := (span_ge t).trans ((allot t).trans hR)
    have := grew.monotone he
    have := roomy R
    exact Or.inl (short_success h (by omega))
  have hh := allot_mono (Nat.le_of_not_gt h)
  exact Or.inr (bigger hh (long_success hr (hh.trans hR)))

theorem extreme_width (hr : 0 < r) :
    exactWidth (extreme r) (allowance r) ∧ ∀ m < allowance r, ¬exactWidth (extreme r) m := by
  refine ⟨frequent_stripe (lt_of_lt_of_le hr ((span_ge r).trans (allot r))) ?_,
    fun _ hm => tight hr hm⟩
  intro k
  exact ⟨k+allowance r,Nat.le_add_right _ _,_,long_success hr (Nat.le_add_left _ _)⟩

theorem extreme_numbers (hr : 0 < r) (hR : allowance r ≤ R) :
    obstruction (extreme r) R = r ∧ tolerance (extreme r) R = allowance r := by
  have hx := obstruction_extreme hr ((span_ge r).trans ((allot r).trans hR))
  have hu := (scalar _).mp (extreme_pass hr) R
  rw [hx] at hu
  refine ⟨hx,le_antisymm hu ?_⟩
  have he : firstPass (extreme r) R (tolerance (extreme r) R) := Nat.find_spec _
  by_contra! h
  exact fail_small hR h hr (he.2.resolve_left (by omega))

end Erdos332.Quota.Law.Fixed.Inspection
