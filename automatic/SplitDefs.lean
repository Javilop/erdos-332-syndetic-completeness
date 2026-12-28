import Criterion

/-! # The Moser–de Bruijn list and the two-sided test
Use the left coordinate as an equation to avoid truncated subtraction.
-/

namespace Erdos332.Split

def x (i : ℕ) : ℕ :=
  if h : i = 0 then 0 else 4 * x (i/2) + i%2
termination_by i
decreasing_by omega

def Hits (A : Set ℕ) : Prop :=
  ∀ L : ℕ, ∃ t : ℕ, ∀ i : ℕ, i + 2 ≤ L →
    (t + x i ∈ A ∨ t + x (i+1) ∈ A) ∧
    ∃ b ∈ A, b + 2*x i = t ∨ b + 2*x (i+1) = t

def Width (A : Set ℕ) (W : ℕ) : Prop :=
  ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z + W

theorem zero : x 0 = 0 := by
  rw [x]
  simp

theorem split (i : ℕ) : x i = 4*x (i/2) + i%2 := by
  by_cases h : i = 0
  · subst i; simp [zero]
  · rw [x.eq_1 i, dite_eq_right h]

theorem even (i : ℕ) : x (2*i) = 4*x i := by
  rw [split, show 2*i / 2 = i by omega]
  omega

theorem odd (i : ℕ) : x (2*i+1) = 4*x i+1 := by
  rw [split, show (2*i+1) / 2 = i by omega]
  omega

theorem grows (i : ℕ) : i ≤ x i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h : i = 0
    · omega
    have := ih (i/2) (by omega)
    rw [split i]; omega

#print axioms zero
#print axioms split
#print axioms even
#print axioms odd
#print axioms grows

end Erdos332.Split
