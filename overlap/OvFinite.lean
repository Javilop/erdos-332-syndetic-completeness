import Criterion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite real vectors. No infinite-dimensional or analytic assumptions. -/
namespace Erdos332.Overlap
open Finset
noncomputable section
set_option autoImplicit false

abbrev Vec := ℕ → ℝ
abbrev Row := ℕ → Vec

def dot (m : ℕ) (x y : Vec) : ℝ := ∑ d ∈ range m, x d * y d

def en (m : ℕ) (x : Vec) := dot m x x

def seg (x : Row) (s k : ℕ) : Vec := fun d => ∑ i ∈ range k, x (s+i) d

theorem flipDot (m : ℕ) (x y : Vec) : dot m x y = dot m y x := by
  simp only [dot, mul_comm]

theorem dot_add (m : ℕ) (x y z : Vec) :
    dot m (x+y) z = dot m x z + dot m y z := by
  simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]

theorem en_add (m : ℕ) (x y : Vec) :
    en m (x+y) = en m x + 2 * dot m x y + en m y := by
  unfold en
  rw [dot_add,flipDot m x (x+y),dot_add,flipDot m y (x+y),dot_add, flipDot m y x]
  ring

theorem en_nonneg (m : ℕ) (x : Vec) : 0 ≤ en m x := by
  unfold en dot
  exact sum_nonneg fun d _ => mul_self_nonneg (x d)

theorem weighted (m : ℕ) (x y : Vec) (a b : ℝ) :
    2*a*b*dot m x y ≤ a^2*en m x + b^2*en m y := by
  simp only [en,dot, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun d _ => by nlinarith only [sq_nonneg (a*x d-b*y d)]

theorem pair_bound (m : ℕ) (x y : Vec) :
    2 * dot m x y ≤ en m x + en m y := by
  simpa using weighted m x y 1 1

theorem seg_add (x : Row) (s k l : ℕ) :
    seg x s (k+l) = seg x s k + seg x (s+k) l := by
  funext d
  simp only [seg,sum_range_add,Pi.add_apply,add_assoc]

theorem seg_one (x : Row) (s : ℕ) : seg x s 1 = x s := by
  ext d
  simp [seg]

theorem seg_pair (x : Row) (s a k : ℕ) :
    seg (fun i => x i + x (i+a)) s k = seg x s k + seg x (s+a) k := by
  funext d
  simp only [seg, Pi.add_apply, sum_add_distrib, add_right_comm s a]

theorem seg_dot (m : ℕ) (x y : Row) (s t k l : ℕ) :
    dot m (seg x s k) (seg y t l) =
      ∑ i ∈ range k, ∑ j ∈ range l, dot m (x (s+i)) (y (t+j)) := by
  simp only [dot,seg,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem concat {m : ℕ} {x y : Vec} {C a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : en m x ≤ C*a^2) (hy : en m y ≤ C*b^2) :
    en m (x+y) ≤ C*(a+b)^2 := by
  rw [en_add]
  have pos : 0 < a*b := mul_pos ha hb
  have bd : dot m x y ≤ C*a*b := by
    apply le_of_mul_le_mul_left _ pos
    nlinarith only [weighted m x y b a, mul_le_mul_of_nonneg_left hx (sq_nonneg b),
      mul_le_mul_of_nonneg_left hy (sq_nonneg a)]
  nlinarith only [hx,hy,bd]

end
end Erdos332.Overlap
