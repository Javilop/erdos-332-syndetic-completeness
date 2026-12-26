import Results

/-! Independent public statement checks. The right hand sides below are
spelled out without the private witness, address or window machinery. -/
namespace Erdos332
open Set

example (A : Set ℕ) :
    (∃ M : ℕ, ∀ N n : ℕ, ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ N ≤ a ∧ a < b ∧
        n ≤ b - a ∧ b - a ≤ n + M) ↔
    ∃ M : ℕ, M > 0 ∧ ∀ z : ℤ, ∃ d : ℤ,
      Set.Infinite { (a,b) : ℕ × ℕ | a ∈ A ∧ b ∈ A ∧ (a : ℤ) - b = d } ∧
        z ≤ d ∧ d < z + (M : ℤ) :=
  natural_iff A

example (p : ℕ → ℕ) :
    Continuous (output p) ∧ ∀ x : (ℕ × ℕ → Bool),
      (HasBoundedGaps (D_A {a | output p x a = true}) ↔
        ∃ m : ℕ, ∀ N : ℕ, ∃ n ≥ N, x (m,n) = true) :=
  ⟨continuous_output p,reduction p⟩

example : ¬ SigmaThree {x : Tape | ¬ HasBoundedGaps (D_A (ones x))} :=
  not_pi_locus

example (g : ℕ → ℕ) (hg : Monotone g) (hu : ∀ M : ℕ, ∃ n, M ≤ g n)
    (P : Set Tape) (hp : SigmaThree P) :
    ∃ F : Tape → Tape, Continuous F ∧ F ⁻¹' locus = P ∧ ∀ x,
      (∀ N : ℕ, (ones (F x) ∩ Iic N).ncard ≤ g N) ∧
      (∀ K : ℕ, ∃ L : ℕ, ∀ N ≥ L, ∀ z : ℕ,
          K * (ones (F x) ∩ Ico z (z+N)).ncard ≤ N) ∧
      (x ∈ P → ∃ m : ℕ, ∀ d : ℤ, (2^m : ℤ) ∣ d → d ∈ D_A (ones (F x))) ∧
      (x ∉ P → D_A (ones (F x)) ⊆ {0}) :=
  sparse_universal g hg hu P hp

end Erdos332

#print axioms Erdos332.mem_iff
#print axioms Erdos332.tails_iff
#print axioms Erdos332.erdos_332
#print axioms Erdos332.window_open
#print axioms Erdos332.upper
#print axioms Erdos332.continuous_output
#print axioms Erdos332.recurrent_slot
#print axioms Erdos332.finite_columns
#print axioms Erdos332.multiples
#print axioms Erdos332.gaps_of_multiples
#print axioms Erdos332.reduction
#print axioms Erdos332.continuous_reduction
#print axioms Erdos332.sigma_locus
#print axioms Erdos332.pulse_continuous
#print axioms Erdos332.pulse_frequent
#print axioms Erdos332.universal
#print axioms Erdos332.sigma_complete
#print axioms Erdos332.sigma_diagonal
#print axioms Erdos332.strict
#print axioms Erdos332.no_separator
#print axioms Erdos332.no_simple_sufficient
#print axioms Erdos332.not_pi_locus
#print axioms Erdos332.output_interval_bound
#print axioms Erdos332.output_banachZero
#print axioms Erdos332.exists_sparse_padding
#print axioms Erdos332.natural_iff
#print axioms Erdos332.zero_mem
#print axioms Erdos332.many_of_source
#print axioms Erdos332.budget_closed
#print axioms Erdos332.sparse_universal
#print axioms Erdos332.sparse_barrier
