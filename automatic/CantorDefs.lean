import Criterion

namespace Erdos332.Cantor

def e (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else 3 * e (n/2) + n%2
termination_by n
decreasing_by omega

def Hits (A : Set ℕ) (k : ℕ) : Prop :=
  ∀ L : ℕ, ∃ t : ℕ, ∀ n : ℕ, n + k ≤ L →
    ∃ j : ℕ, n ≤ j ∧ j < n + k ∧ t + e j ∈ A

def Width (A : Set ℕ) (W : ℕ) : Prop :=
  ∀ t : ℤ, ∃ d ∈ D_A A, t ≤ d ∧ d < t + W

end Erdos332.Cantor
