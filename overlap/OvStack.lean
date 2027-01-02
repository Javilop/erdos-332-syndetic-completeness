import OvBound
import Mathlib.Analysis.Real.Sqrt

/-! Average the Gram matrix over all translations of a smaller square. -/
namespace Erdos332.Overlap
open Finset
noncomputable section
set_option autoImplicit false

def join (m : ℕ) (x y : Vec) : Vec := fun i => if i < m then x i else y (i-m)

theorem join_dot (m n : ℕ) (x y z t : Vec) :
    dot (m+n) (join m x y) (join m z t) = dot m x z + dot n y t := by
  simp only [dot,sum_range_add]
  congr 1
  · exact sum_congr rfl fun i hi => by simp [join,mem_range.mp hi]
  · exact sum_congr rfl fun i _ => by simp [join]

def pile (m : ℕ) (u : Row) : ℕ → Row
  | 0 => fun _ _ => 0
  | k+1 => fun i => join (k*m) (pile m u k i) (u (k+i))

theorem pile_dot (m : ℕ) (u : Row) (k i j : ℕ) :
    dot (k*m) (pile m u k i) (pile m u k j) =
      ∑ t ∈ range k, dot m (u (t+i)) (u (t+j)) := by
  induction k with
  | zero => simp [dot]
  | succ k ih => rw [pile, Nat.succ_mul,join_dot,ih,sum_range_succ]

def blend (m k : ℕ) (u : Row) : Row := fun i d => pile m u k i d / Real.sqrt k

theorem pull_div {l : ℕ} (f : ℕ → ℝ) (b : ℝ) :
    (∑ i ∈ range l, f i / b) = (∑ i ∈ range l, f i) / b := by
  simp only [div_eq_mul_inv, sum_mul]

theorem blend_dot (m : ℕ) (u : Row) (k i j : ℕ) :
    dot (k*m) (blend m k u i) (blend m k u j) =
      (∑ t ∈ range k, dot m (u (t+i)) (u (t+j))) / k := by
  rw [← pile_dot]
  simp only [dot,blend,div_mul_div_comm,← sq,Real.sq_sqrt (Nat.cast_nonneg k),pull_div]

theorem blend_seg (m : ℕ) (u : Row) (k s l : ℕ) :
    en (k*m) (seg (blend m k u) s l) =
      (∑ t ∈ range k, en m (seg u (t+s) l)) / k := by
  simp only [en,seg_dot,blend_dot,pull_div, add_assoc]
  congr 1
  rw [sum_comm (s:=range k)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem blend_rich {m H : ℕ} {u v : Row} (hr : rich m H u v)
    {k h : ℕ} (hk : 0 < k) (hle : k+h ≤ H) : rich (k*m) h (blend m k u) (blend m k v) := by
  intro s l hl hs
  rw [blend_seg, blend_seg, ← le_sub_iff_add_le', ← sub_div]
  have bd : ∀ t ∈ range k, (l:ℝ)^2 ≤
        en m (seg u (t+s) l) - en m (seg v (t+s) l) := by
    intro t ht
    have := mem_range.mp ht
    linarith only [hr (t+s) l hl (by omega)]
  have sum := sum_le_sum bd
  rw [sum_const,card_range,nsmul_eq_mul,sum_sub_distrib] at sum
  exact (le_div_iff₀' (by positivity : 0 < (k:ℝ))).mpr sum

end
end Erdos332.Overlap
