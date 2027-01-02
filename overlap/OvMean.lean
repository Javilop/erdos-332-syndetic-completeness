import OvPack

/-! A translated average differs from the original one only at its endpoints. -/
namespace Erdos332.Overlap
open Finset
noncomputable section
set_option autoImplicit false

theorem dot_seg (m : ℕ) (x : Vec) (y : Row) (s k : ℕ) :
    dot m x (seg y s k) = ∑ i ∈ range k, dot m x (y (s+i)) := by
  simp only [dot,seg,mul_sum]
  exact sum_comm

theorem point_bound {m H L : ℕ} {u : Row} {b : ℝ} (hl : L ≤ H)
    (he : ∀ i < H, en m (u i) ≤ b) (i : ℕ) (hi : i < H) :
    |dot m (seg u 0 L) (u i)| ≤ L*b := by
  rw [flipDot,dot_seg]
  have bd : ∀ t ∈ range L, |dot m (u i) (u (0+t))| ≤ b := by
    intro t ht
    have hh := he (0+t) ((show 0+t < L by simpa using mem_range.mp ht).trans_le hl)
    rw [abs_le]
    constructor
    · linarith only [weighted m (u i) (u (0+t)) 1 (-1),he _ hi,hh]
    · linarith only [pair_bound m (u i) (u (0+t)),he _ hi,hh]
  apply le_trans (abs_sum_le_sum_abs _ _)
  simpa using (sum_le_sum bd)

theorem shift_bound {m H L p : ℕ} {u : Row} {b : ℝ} (hl : L+p ≤ H)
    (he : ∀ i < H, en m (u i) ≤ b) :
    en m (seg u 0 L) - 2*p*L*b ≤
      ∑ t ∈ range L, dot m (seg u 0 L) (u (t+p)) := by
  let f (t : ℕ) := dot m (seg u 0 L) (u t)
  have bd : ∀ s, s+p ≤ H → |∑ t ∈ range p, f (s+t)| ≤ p*(L*b) := by
    intro s hs
    apply le_trans (abs_sum_le_sum_abs _ _)
    have h : ∀ t ∈ range p, |f (s+t)| ≤ L*b :=
      fun t ht => point_bound (by omega) he _ (by have := mem_range.mp ht; omega)
    simpa using sum_le_sum h
  have comp : (∑ t ∈ range L, f t) + (∑ t ∈ range p, f (L+t)) =
      (∑ t ∈ range p, f t) + (∑ t ∈ range L, f (t+p)) := by
    rw [← sum_range_add,Nat.add_comm L, sum_range_add]
    simp only [add_comm p]
  have hs := (abs_le.mp (bd L hl)).1
  have hs' := (abs_le.mp (bd 0 (by omega))).2
  simp only [zero_add] at hs'
  rw [en,dot_seg]
  simp only [zero_add]
  change (∑ t ∈ range L, f t) - 2*p*L*b ≤ (∑ t ∈ range L, f (t+p))
  linarith only [comp,hs,hs']

theorem mean_lower {m H L P : ℕ} {u : Row} {b : ℝ} {p : ℕ → ℕ} {n : ℕ}
    (hl : L+P ≤ H) (hp : ∀ i < n, p i ≤ P) (hb : 0 ≤ b)
    (he : ∀ i < H, en m (u i) ≤ b) :
    n*(en m (seg u 0 L)-2*P*L*b) ≤
      ∑ t ∈ range L, dot m (seg u 0 L) (comb p n u t) := by
  simp only [comb,dot_seg,zero_add]
  rw [sum_comm]
  have hh : ∀ i ∈ range n, en m (seg u 0 L)-2*P*L*b ≤
      ∑ t ∈ range L, dot m (seg u 0 L) (u (t+p i)) := by
    intro i hi
    have hh := hp i (mem_range.mp hi)
    have hi' : (p i:ℝ) ≤ P := by exact_mod_cast hh
    have hp' : 2*(p i:ℝ)*L*b ≤ 2*P*L*b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hi' (by norm_num)) (by positivity)) hb
    exact (sub_le_sub_left hp' _).trans (shift_bound (by omega) he)
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum hh

end
end Erdos332.Overlap
