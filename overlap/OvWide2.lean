import OvWide1

/-! A rank-130 Gram difference. At each position use a center unit vector
and two opposite unit vectors. Their disjointness controls the trace. -/
namespace Erdos332.Overlap.Cycle
open Finset
noncomputable section
set_option autoImplicit false

def unitAt (x : ℕ) : Vec := fun i => if i=x%129 then 1 else 0
def opp (x : ℕ) : Vec := unitAt (x+64) + unitAt (x+65)

theorem basic (x y : ℕ) :
    dot 129 (unitAt x) (unitAt y) = if x%129=y%129 then 1 else 0 := by
  simp [dot,unitAt,eq_comm,Nat.mod_lt _ (by decide : 0 < 129)]

theorem cross_unit (x y : ℕ) : dot 129 (opp x) (unitAt y) = miss x y := by
  rw [opp,dot_add,basic,basic]
  unfold miss far
  split_ifs <;> first | norm_num;done | omega

theorem own (x : ℕ) : dot 129 (opp x) (opp x) = 2 := by
  rw [opp,dot_add,flipDot,flipDot 129 (unitAt (x+65)),dot_add,dot_add]
  simp only [basic]
  split_ifs <;> first | norm_num;done | omega

def top (x : ℕ) : Vec := join 1 (fun _ => 2) (unitAt x - opp x)
def bot (x : ℕ) : Vec := join 1 (fun _ => 0) (unitAt x + opp x)

theorem subtract (m : ℕ) (u v w : Vec) :
    dot m (u-v) w = dot m u w - dot m v w := by
  simp only [dot,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem positive_dot (x y : ℕ) :
    dot 130 (top x) (top y) = 4 +
      ((dot 129 (unitAt y) (unitAt x) - miss y x) -
       (miss x y - dot 129 (opp y) (opp x))) := by
  unfold top
  rw [join_dot 1 129,subtract,flipDot 129 (unitAt x),subtract,
      flipDot 129 (opp x),subtract,flipDot 129 (unitAt y) (opp x),cross_unit,cross_unit]
  norm_num [dot]

theorem top_cost (x : ℕ) : dot 130 (top x) (top x) = 7 := by
  rw [positive_dot,own,basic]
  have e : ¬far x x := by unfold far;omega
  norm_num [miss,e]

theorem raw (x y : ℕ) :
    dot 130 (top x) (top y) - dot 130 (bot x) (bot y) = 4 * (ok x y : ℝ) := by
  rw [positive_dot]
  unfold bot
  rw [join_dot 1 129,dot_add,flipDot 129 (unitAt x) (_+_),dot_add,
      flipDot 129 (opp x) (_+_),dot_add,flipDot 129 (unitAt y) (opp x),cross_unit,cross_unit]
  have z : dot 1 (fun _ => 0) (fun _ => 0) = 0 := by simp [dot]
  rw [z]
  unfold ok miss
  have eq : far x y ↔ far y x := by unfold far;omega
  by_cases e : far x y
  · simp only [e,eq.mp e,ite_true,Nat.cast_one,Nat.cast_zero];ring
  · simp only [ite_eq_right e,ite_eq_right (mt eq.mpr e),Nat.cast_one,Nat.cast_zero];ring

def tune (v : Vec) : Vec := fun t => Real.sqrt (2/7) * v t
def up (N : ℕ) : Row := fun i => tune (top (i/N))
def lo (N : ℕ) : Row := fun i => tune (bot (i/N))

theorem tuned (x y : Vec) : dot 130 (tune x) (tune y) = 2/7 * dot 130 x y := by
  unfold dot tune
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2/7)]

theorem price (N i : ℕ) : en 130 (up N i) = 2 := by
  unfold en up
  rw [tuned,top_cost]
  norm_num

theorem match_dot (N i j : ℕ) :
    dot 130 (up N i) (up N j) - dot 130 (lo N i) (lo N j) = 8/7 * ok (i/N) (j/N) := by
  unfold up lo
  rw [tuned,tuned,← mul_sub,raw]
  ring

theorem block (N H : ℕ) (hn : 0 < N) : rich 130 H (up N) (lo N) := by
  intro s k _ _
  rw [← le_sub_iff_add_le',en,en,seg_dot,seg_dot,← sum_sub_distrib]
  calc
    (k:ℝ)^2 = ∑ _ ∈ range k, (k:ℝ) := by simp [pow_two]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      rw [← sum_sub_distrib]
      simp only [match_dot,← mul_sum]
      have h : (7:ℝ)*k ≤ 8*∑ j ∈ range k, (ok ((s+i)/N) ((s+j)/N):ℝ) := by
        exact_mod_cast row N s k i hn (mem_range.mp hi)
      linarith

end
end Erdos332.Overlap.Cycle
