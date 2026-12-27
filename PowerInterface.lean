import PowerBase

noncomputable section
namespace Erdos332.Power

/-- All fixed dilates of each label seen arbitrarily late are realized
at arbitrarily large cross pairs. Any bounded cross pair beyond a variable
index cutoff agrees with a dilate of some later label. -/
def crossSpec (k : ℕ) (β : ℝ) (d : ℕ → ℕ) : Prop :=
  (∀ a, returns d a → ∀ t : ℕ, 1 ≤ t → ∀ N : ℕ, ∃ m n : ℕ, N ≤ m ∧ N ≤ n ∧
      ⌊(β * n) ^ k⌋₊ = m ^ k + t ^ k * a) ∧
  (∀ B I : ℕ, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      ((⌊(β * n) ^ k⌋₊ : ℤ) - ↑(m^k : ℕ)).natAbs ≤ B →
      ∃ j ≥ I, ∃ t : ℕ, 1 ≤ t ∧ ⌊(β * n) ^ k⌋₊ = m ^ k + t ^ k * d j)

def nonIntegral (k : ℕ) (β : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ m : ℕ, (β * n) ^ k ≠ (m : ℝ)

end Erdos332.Power
