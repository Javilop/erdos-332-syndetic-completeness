import ReturnModel

/-! A bounded phase search. After subtracting an integral slope,
25 steps suffice near a turning point of the quadratic phase. -/
namespace Erdos332.Returns
set_option autoImplicit false

theorem crossing (f : ℕ → ℝ) (N : ℕ) {y : ℝ} (a : f 0 ≤ y) (b : y < f N) :
    ∃ n < N, f n ≤ y ∧ y < f (n+1) := by
  induction N with
  | zero => exact False.elim (not_lt.mpr a b)
  | succ k ih =>
    rcases le_or_gt (f k) y with h|h
    · exact ⟨k,by omega,h,b⟩
    obtain ⟨n,l,g⟩ := ih h
    exact ⟨n,by omega,g⟩

theorem flatten {α : ℝ} (lo : 1/500 < α) (r : ℕ) :
    ∃ s : ℕ, r < s ∧ s ≤ r + 251 ∧
      ∃ k : ℤ, 0 ≤ α * (2*(s:ℝ)+1) - k ∧ α * (2*(s:ℝ)+1) - k ≤ 2*α := by
  let f : ℕ → ℝ := fun i => α * (2*((r:ℝ)+1+i)+1)
  let k := ⌊f 0⌋ + 1
  have a : f 0 ≤ k := by
    dsimp [k]; push_cast; linarith [Int.lt_floor_add_one (f 0)]
  have b : (k : ℝ) < f 250 := by
    have d : f 0 + 1 < f 250 := by dsimp [f]; push_cast; linarith
    dsimp [k]; push_cast; linarith [Int.floor_le (f 0)]
  obtain ⟨n,hn,le,gt⟩ := crossing f 250 a b
  refine ⟨r+1+(n+1), by omega, by omega, k, ?_⟩
  dsimp [f] at le gt
  push_cast at le gt ⊢
  constructor <;> linarith only [le,gt]

theorem trace {α : ℝ} (lo : 1/500 < α) (hi : α < 1/499)
    (s : ℕ) (k : ℤ) (a : 0 ≤ α*(2*(s:ℝ)+1) - k) (b : α*(2*(s:ℝ)+1) - k ≤ 2*α) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 25 ∧ Near (α*((s+t:ℕ):ℝ)^2) (1/2) (1/18) := by
  let f : ℕ → ℝ := fun i => α*((s:ℝ)+i)^2 - k*i
  let z := ⌊f 0 - 4/9⌋ + 1
  have a0 : f 0 ≤ (z:ℝ)+4/9 := by
    dsimp [z]; push_cast; linarith [Int.lt_floor_add_one (f 0 - 4/9)]
  have b0 : (z:ℝ)+4/9 < f 25 := by
    have d : f 0 + 1 < f 25 := by dsimp [f]; push_cast; linarith only [a,lo]
    dsimp [z]; push_cast; linarith only [d, Int.floor_le (f 0 - 4/9)]
  obtain ⟨n,hn,left,right⟩ := crossing f 25 a0 b0
  have stride : f (n+1) < f n + 1/9 := by
    have e : (n:ℝ) ≤ 24 := by exact_mod_cast (show n ≤ 24 by omega)
    have h := mul_le_mul_of_nonneg_left e (show 0 ≤ α by linarith)
    dsimp [f]; push_cast; linarith only [b,hi,h]
  refine ⟨n+1,by omega,by omega,z+k*(n+1:ℕ),?_⟩
  rw [abs_lt]
  dsimp [f] at left right stride
  push_cast at left right stride ⊢
  constructor <;> linarith only [left,right,stride]

theorem phase {α : ℝ} (lo : 1/500 < α) (hi : α < 1/499) (r : ℕ) :
    ∃ d : ℕ, r < d ∧ d ≤ r+300 ∧ Near (α*(d:ℝ)^2) (1/2) (1/18) := by
  obtain ⟨s,a,b,k,h,g⟩ := flatten lo r
  obtain ⟨t,c,e,w⟩ := trace lo hi s k h g
  exact ⟨s+t, by omega, by omega, w⟩

end Erdos332.Returns
