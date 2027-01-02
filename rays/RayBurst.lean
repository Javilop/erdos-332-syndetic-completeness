import RayShort

/-! No irrationality assumption. A zero denominator error is excluded by a unit hit. -/
noncomputable section
namespace Erdos332.Rays
open Set
set_option autoImplicit false

theorem reverse {α : ℝ} (ha : 0 ≤ α) (hy : onesClose (offset α)) : small α := by
  intro Q e he
  obtain ⟨b,hb⟩ := exists_nat_gt (2/e)
  let H := b+Q+2
  have hH : 2 ≤ H := by unfold H; omega
  have hQ : Q ≤ H := by unfold H; omega
  have hB : 2 < (H:ℝ)*e := by
    have hh : (b:ℝ) ≤ H := by exact_mod_cast (show b ≤ H by unfold H; omega)
    exact ((div_lt_iff₀ he).mp hb).trans_le (mul_le_mul_of_nonneg_right hh he.le)
  obtain ⟨n,k,hk,hn,one,two⟩ := hy H (by omega)
  let x := ⌊α*n+1/2⌋₊
  let y := ⌊α*↑(n+k)+1/2⌋₊
  have xy : x ≤ y := by
    apply Nat.floor_mono
    push_cast
    linarith only [mul_nonneg ha (Nat.cast_nonneg (α := ℝ) k)]
  let p := y-x
  refine ⟨p,k,hQ.trans hk,no_zero hH hk hn one p,?_⟩
  have id : α*k-p = (α*↑(n+k)-y) - (α*n-x) := by
    unfold p
    rw [Nat.cast_sub xy]
    push_cast
    ring
  have h₁ : |α*k-p| ≤ nearestError (α*↑(n+k)) + nearestError (α*n) := by
    rw [id]
    exact abs_sub _ _
  have hn' : (H:ℝ)*k ≤ n := by exact_mod_cast hn
  have hn₂ : (H:ℝ)*k ≤ ↑(n+k) := by push_cast; linarith
  obtain ⟨ha',h₃⟩ := one_bounds one
  obtain ⟨hb',h₄⟩ := one_bounds two
  have i₁ := (mul_le_mul_of_nonneg_right hn' ha'.le).trans h₃
  have i₂ := (mul_le_mul_of_nonneg_right hn₂ hb'.le).trans h₄
  have top := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (H:ℝ)*k by positivity)
  have rel : (H:ℝ)*((k:ℝ)*|α*k-p|) < (H:ℝ)*e := by
    linarith only [i₁,i₂,top,hB]
  exact lt_of_mul_lt_mul_left rel (Nat.cast_nonneg _)

theorem burst_iff {α : ℝ} (ha : 0 ≤ α) : onesClose (offset α) ↔ small α :=
  ⟨reverse ha,forward⟩

theorem burst_full {s : ℕ → ℕ} (hs : ∀ n : ℕ, n ≤ s n) {α : ℝ}
    (ha : 0 ≤ α) (hy : onesClose (offset α)) : D_A (islands s α) = univ :=
  islands_full hs (reverse ha hy)

end Erdos332.Rays
