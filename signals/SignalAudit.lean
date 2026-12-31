import SignalBlind

/-! Public statements. The input side of the main equivalence uses
only counts in intervals, sample sizes and a path of real heights
represented by integer ratios. -/
namespace Erdos332.Signal

set_option autoImplicit false

theorem raw_statistics (xs : List ℕ) (hs : xs.Pairwise (· < ·)) :
    let L := xs.length
    let ds := scan L xs
    rise xs = L + 2*ds.length ∧ X xs = 2*mass ds ∧ Y xs = 2*energy ds :=
  ⟨(first_two hs).1,moments hs⟩

/-- Rational thresholds for 1 + 4 times the variance. -/
theorem critical_value (A : Set ℕ) (p q : ℕ) (hq : 0 < q) :
    reaches A p q ↔ ∃ M : ℕ, 0 < M ∧ q*M^2 ≤ p ∧
      ∀ z : ℤ, ∃ s ∈ D_A A, z ≤ s ∧ s < z+(M:ℤ) :=
  rational hq

theorem least_cost {A : Set ℕ} {M : ℕ} (hm : 0 < M)
    (ha : width A M) (hn : ∀ k < M, ¬width A k)
    (p q : ℕ) (hq : 0 < q) : reaches A p q ↔ q*M^2 ≤ p :=
  optimal hm ha hn p q hq

theorem count_paths (A : Set ℕ) (M : ℕ) (hm : 0 < M) :
    connected A M ↔ ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+(M:ℤ) :=
  sharp hm

/-- A witness needs only N+1 edges at sample floor N. -/
theorem short_path (A : Set ℕ) (M N : ℕ) (hm : 0 < M) (h : width A M) :
    ∃ f : ℕ → List ℕ, (∀ i, node A M N (f i)) ∧ X (f 0) = 0 ∧
      N * (f (N+1)).length ≤ X (f (N+1)) ∧ ∀ i, step (f i) (f (i+1)) :=
  path_of_width hm h N

theorem fixed_means (A : Set ℕ) (M : ℕ) :
    quadratic A M ↔ ∀ z : ℤ, ∃ t ∈ D_A A, z ≤ t ∧ t < z+(M:ℤ) :=
  quadratic_iff A M

theorem census_formula (A : Set ℕ) :
    (∃ M : ℕ, 0 < M ∧ connected A M) ↔ HasBoundedGaps (D_A A) :=
  all_sets A

/-- The sufficient direction requested in the main question. -/
theorem main_question (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) :=
  erdos_332 A

/-- At these cost and height bounds the least signed width is exactly four. -/
theorem hidden_tail (A : Set ℕ) (h : blind A)
    (h0 : ∀ x ∈ A, ∀ y ∈ A, x < y → x+4 ≤ y) :
    width A 4 ∧ ∀ k < 4, ¬width A k :=
  blind_optimal h h0

end Erdos332.Signal

#print axioms Erdos332.Signal.row_nil
#print axioms Erdos332.Signal.row_mem
#print axioms Erdos332.Signal.row_len
#print axioms Erdos332.Signal.row_unique
#print axioms Erdos332.Signal.zero_mem
#print axioms Erdos332.Signal.slot
#print axioms Erdos332.Signal.assemble
#print axioms Erdos332.Signal.bracket
#print axioms Erdos332.Signal.ignore_zero
#print axioms Erdos332.Signal.variance_bound
#print axioms Erdos332.Signal.mix_numbers
#print axioms Erdos332.Signal.mixture
#print axioms Erdos332.Signal.sample_of_width
#print axioms Erdos332.Signal.outside
#print axioms Erdos332.Signal.lower_sum
#print axioms Erdos332.Signal.many_pairs
#print axioms Erdos332.Signal.near_cap
#print axioms Erdos332.Signal.bounded_rows
#print axioms Erdos332.Signal.positive_hits
#print axioms Erdos332.Signal.width_of_abundant
#print axioms Erdos332.Signal.width_of_sample
#print axioms Erdos332.Signal.exact_at
#print axioms Erdos332.Signal.exact
#print axioms Erdos332.Signal.aggregate_suffices
#print axioms Erdos332.Signal.overlap
#print axioms Erdos332.Signal.overlap_row
#print axioms Erdos332.Signal.census_aux
#print axioms Erdos332.Signal.census_eq
#print axioms Erdos332.Signal.scan_cap
#print axioms Erdos332.Signal.ramp
#print axioms Erdos332.Signal.tent_area
#print axioms Erdos332.Signal.tent_height
#print axioms Erdos332.Signal.first_two
#print axioms Erdos332.Signal.third
#print axioms Erdos332.Signal.good_iff
#print axioms Erdos332.Signal.quadratic_iff
#print axioms Erdos332.Signal.proportion
#print axioms Erdos332.Signal.moments
#print axioms Erdos332.Signal.crossing
#print axioms Erdos332.Signal.square_control
#print axioms Erdos332.Signal.crossing_mass
#print axioms Erdos332.Signal.upper_cut
#print axioms Erdos332.Signal.width_of_connected
#print axioms Erdos332.Signal.make_node
#print axioms Erdos332.Signal.adjacent
#print axioms Erdos332.Signal.path_of_width
#print axioms Erdos332.Signal.sharp
#print axioms Erdos332.Signal.all_sets
#print axioms Erdos332.Signal.erdos_332
#print axioms Erdos332.Signal.lower_cut
#print axioms Erdos332.Signal.rational
#print axioms Erdos332.Signal.optimal
#print axioms Erdos332.Signal.blind_reaches
#print axioms Erdos332.Signal.blind_bound
#print axioms Erdos332.Signal.blind_optimal
#print axioms Erdos332.Signal.raw_statistics
#print axioms Erdos332.Signal.critical_value
#print axioms Erdos332.Signal.least_cost
#print axioms Erdos332.Signal.count_paths
#print axioms Erdos332.Signal.short_path
#print axioms Erdos332.Signal.fixed_means
#print axioms Erdos332.Signal.census_formula
#print axioms Erdos332.Signal.main_question
#print axioms Erdos332.Signal.hidden_tail
