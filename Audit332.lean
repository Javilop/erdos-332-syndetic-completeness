import Results
import Threshold332
import Harmonic332
import Witness332
import Window332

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

/-! Inspect the assertions with the gap hypotheses expanded. -/

namespace Erdos332.Rise

open Set

example (A : Set ℕ) (h : ∃ (a : ℕ → ℕ) (C : ℕ), StrictMono a ∧ A = range a ∧
    (∃ K : ℕ, ∀ N : ℕ, ∃ i ≥ N, a (i+1) - a i ≤ K) ∧
    ∀ i, a (i+2) - a (i+1) ≤ a (i+1) - a i + C) :
    HasBoundedGaps (D_A A) := erdos_332_rise A h

example {f : ℕ → ℕ} (hf : Monotone f) :
    (∃ C : ℕ, ∀ i, f i ≤ C) ↔
      ∀ a : ℕ → ℕ, StrictMono a →
        (∀ i, a (i+2) - a (i+1) ≤ a (i+1) - a i + f (a (i+1) - a i)) →
        (∀ K : ℕ, ∃ L : ℕ, ∀ N ≥ L, ∀ z : ℕ, K * (range a ∩ Ico z (z+N)).ncard ≤ N) →
        (HasBoundedGaps (D_A (range a)) ↔
          ∃ K : ℕ, ∀ N : ℕ, ∃ i ≥ N, a (i+1) - a i ≤ K) := threshold hf

end Erdos332.Rise

namespace Erdos332.Rise.Scheduled

open Set Filter

example {f g : ℕ → ℕ} (hf : Monotone f) (hu : ∀ M, ∃ n, M ≤ f n)
    (hg : Monotone g) (hG : ∀ M, ∃ n, M ≤ g n) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ a 0 = 0 ∧
      (∀ i, a (i+2) - a (i+1) ≤ a (i+1) - a i + f ((a (i+1) - a i))) ∧
      (∃ K, ∀ N, ∃ i ≥ N, a (i+1) - a i ≤ K) ∧
      (∀ K : ℕ, ∃ L, ∀ N ≥ L, ∀ z : ℕ, K * (range a ∩ Ico z (z+N)).ncard ≤ N) ∧
      ¬ HasBoundedGaps (D_A (range a)) ∧
      (∃ B, ∀ N ≥ B, N < (range a ∩ Icc 1 N).ncard * g N) ∧
      Tendsto (fun n => ∑ i ∈ Finset.range n, (1 : ℝ) / a (i+1)) atTop atTop :=
  frequent_counterexample hf hu hg hG

end Erdos332.Rise.Scheduled

namespace Erdos332.Rise.Separation

open Set

example :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      (∀ j, a (j+2) - a (j+1) ≤ a (j+1) - a j + 1) ∧
      (∃ K, ∀ N, ∃ i ≥ N, a (i+1) - a i ≤ K) ∧
      (∀ K : ℕ, ∃ L, ∀ N ≥ L, ∀ z : ℕ, K * (range a ∩ Ico z (z+N)).ncard ≤ N) ∧
      (∀ M, ∃ i, M ≤ a (i+1) - a i) ∧ D_A (range a) = univ ∧
      riseCondition (range a) ∧ ¬ Reference.sufficientCondition (range a) :=
  separated

end Erdos332.Rise.Separation

namespace Erdos332.Rise.Packing
open Set (range)
set_option autoImplicit false

example :
    ∃ F : ℕ → ℕ, StrictMono F ∧ F 0 = 0 ∧ (∀ j, F j + 3 ≤ F (j+1)) ∧
      ∃ e : ℕ → ℕ, e 0 = 0 ∧ (∀ i, e i ≤ 1) ∧
      (∀ m n, m < n → ∀ i j, i < j → tri n + e n + F i ≠ tri m + e m + F j) :=
  ⟨shifts,shifts_mono,rfl,shifts_step,bits,bits_zero,bits_le,shifts_avoid⟩

example :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      (∀ i, a (i+2) - a (i+1) ≤ a (i+1) - a i + 3) ∧
      (∃ K : ℕ, ∀ N, ∃ i ≥ N, a (i+1) - a i ≤ K) ∧
      (∀ K : ℕ, ∃ L, ∀ N ≥ L, ∀ z, K * (range a ∩ Set.Ico z (z+N)).ncard ≤ N) ∧
      (∀ K : ℕ, ∃ i, K ≤ a (i+1) - a i) ∧
      (∃ M : ℕ, M > 0 ∧ ∀ z : ℤ, ∃ s ∈ D_A (range a), z ≤ s ∧ s < z + (M : ℤ)) ∧
      riseCondition (range a) ∧ ¬ Separation.Reference.sufficientCondition (range a) ∧
      ∃ F : ℕ → ℤ, StrictMono F ∧ ∀ i j, i ≠ j →
        F i - F j ∉ D_A (range a) :=
  double_separation

example (K : ℕ) :
    ∃ S : Finset ℤ, S.card = K ∧
      ∀ f ∈ S, ∀ g ∈ S, f ≠ g → f-g ∉ D_A (range moved) :=
  arbitrary_packing K

example {i j : ℕ} (h : i ≠ j) :
    ({z : ℤ | ∃ a ∈ range moved, (a : ℤ) = z + translations i} ∩
      {z : ℤ | ∃ a ∈ range moved, (a : ℤ) = z + translations j}).Finite :=
  finite_intersection h

example (z : ℤ) : ∃ d ∈ D_A (range moved), z ≤ d ∧ d < z+3 := window_three z

example : (68 : ℤ) ∉ D_A (range moved) := missing_68

end Erdos332.Rise.Packing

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

#print axioms Erdos332.Rise.necessary
#print axioms Erdos332.Rise.sufficient
#print axioms Erdos332.Rise.iff_returns
#print axioms Erdos332.Rise.erdos_332_rise
#print axioms Erdos332.Rise.ramp_holes
#print axioms Erdos332.Rise.holes_persist
#print axioms Erdos332.Rise.copies_sparse
#print axioms Erdos332.Rise.unbounded_counterexample
#print axioms Erdos332.Rise.threshold
#print axioms Erdos332.Rise.positive_example

#print axioms Erdos332.Rise.Scheduled.holes
#print axioms Erdos332.Rise.Scheduled.sparse
#print axioms Erdos332.Rise.Scheduled.counterexample
#print axioms Erdos332.Rise.Scheduled.frequent_counterexample
#print axioms Erdos332.Rise.Scheduled.frequent_threshold
#print axioms Erdos332.Rise.Scheduled.frequent_positive

#print axioms Erdos332.Rise.Separation.local_third
#print axioms Erdos332.Rise.Separation.near_square
#print axioms Erdos332.Rise.Separation.short_ap
#print axioms Erdos332.Rise.Separation.certificate_lower
#print axioms Erdos332.Rise.Separation.concrete_witness
#print axioms Erdos332.Rise.Separation.circular_lower
#print axioms Erdos332.Rise.Separation.no_overlap
#print axioms Erdos332.Rise.Separation.excluded
#print axioms Erdos332.Rise.Separation.separated

#print axioms Erdos332.Rise.Packing.Near.range
#print axioms Erdos332.Rise.Packing.Near.unique
#print axioms Erdos332.Rise.Packing.bits_zero
#print axioms Erdos332.Rise.Packing.bits_le
#print axioms Erdos332.Rise.Packing.shifts_avoid
#print axioms Erdos332.Rise.Packing.lacunary
#print axioms Erdos332.Rise.Packing.moved_mono
#print axioms Erdos332.Rise.Packing.moved_control
#print axioms Erdos332.Rise.Packing.moved_returns
#print axioms Erdos332.Rise.Packing.moved_unbounded
#print axioms Erdos332.Rise.Packing.inside
#print axioms Erdos332.Rise.Packing.recurring_iff
#print axioms Erdos332.Rise.Packing.packing
#print axioms Erdos332.Rise.Packing.arbitrary_packing
#print axioms Erdos332.Rise.Packing.moved_syndetic
#print axioms Erdos332.Rise.Packing.double_separation
#print axioms Erdos332.Rise.Packing.window_three
#print axioms Erdos332.Rise.Packing.finite_intersection
#print axioms Erdos332.Rise.Packing.missing_68
#print axioms Erdos332.Rise.Packing.no_unit_window
