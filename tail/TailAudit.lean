import TailAllScale

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! Public statements. The pinned signatures are in TailTest and
TailAnswer. The ordinary and shifted statistics agree at u=0. -/

theorem stable_inspection (A : Set ℕ) :
    (∃ t, ∀ R ≥ t, tolerance A R ≤ allowance (obstruction (trim A R) R)) →
      HasBoundedGaps (D_A A) := erdos_332 A

theorem same_tail (A B : Set ℕ) (h : ∃ t, ∀ i ≥ t, i ∈ A ↔ i ∈ B) :
    (eventual A ↔ eventual B) ∧ (stable A ↔ stable B) ∧
    (Lift.erdos_332.answer A ↔ Lift.erdos_332.answer B) :=
  ⟨invariant h,anchored_same A B h,Lift.unchanged A B h⟩

theorem first_variant : sigmaTwo {x | eventual (points x)} ∧
    broad {x | eventual (points x)} := eventual_complete

theorem stable_cost : sigmaTwo {x | stable (points x)} ∧
    broad {x | stable (points x)} := stable_complete

theorem reviewer_example (R : ℕ) (h : 1002 ≤ R) :
    ¬ pass (grid 21) R ∧ ¬ pass edited R ∧
    inspect (grid 21) 3 R ∧ inspect edited 3 R :=
  ⟨grid_two (by omega),example_trim h,grid_three R,example_three h⟩

theorem equivalence (A : Set ℕ) (R : ℕ) : inspect A 2 R ↔
    tolerance A R ≤ allowance (obstruction (trim A R) R) := two A R

theorem one_scan (A : Set ℕ) (N k R : ℕ) :
    test A N k R ↔ R < greedy A N R k := scanner A N k R

theorem dyadic (A : Set ℕ) (k R u : ℕ) (hk : 2 ≤ k) :
    horizon R ≤ 2^k * mass A u (horizon R) →
      test (trim A (u+R)) (u+horizon R) k R :=
  endpoint hk

theorem one_quarter (A : Set ℕ) (R : ℕ) :
    horizon R ≤ 4 * hits A (horizon R) →
      pass A R ∧ tolerance A R ≤ allowance (obstruction A R) := quarter

theorem asymptotic (A : Set ℕ) : lowerAbove A 2 →
    ∃ t, ∀ R ≥ t, pass A R ∧ tolerance A R ≤ allowance (obstruction A R) :=
  original_density

theorem periodic_sharp (q : ℕ) (hq : 0 < q) :
    positive (mask q) ∧ (∀ n, hits (mask q) ((4*q+40)*n) = n*q) ∧
      ∀ R ≥ 2*q+20, ∀ u N, ¬test (trim (mask q) u) N 2 R :=
  ⟨runs_positive (mask_runs hq),cycle_count q,fun _ hr _ _ => mask_failure hr⟩

theorem every_scale (A : Set ℕ) (k : ℕ) (hk : 2 ≤ k) (h : atLeast A k) :
    ∀ R, ∃ u, test (trim A (u+R)) (u+horizon R) k R :=
  exact_threshold hk h

theorem inclusion (A : Set ℕ) : positive A → Lift.erdos_332.answer A := superior A

theorem implication (A : Set ℕ) :
    (∃ k t, ∀ R ≥ t, ∃ u, R < greedy (trim A (u+R)) (u+horizon R) R k) →
      HasBoundedGaps (D_A A) := Lift.erdos_332 A

theorem sparse_input : (¬ positive sample) ∧ stable sample ∧
    lifted sample ∧ D_A sample = Set.univ := sample_sparse

theorem strict_layers :
    (stable (grid 21) ∧ ¬eventual (grid 21)) ∧
    (∃ B, Lift.erdos_332.answer B ∧ ¬stable B ∧ D_A B = Set.univ) ∧
    (unlimited (dust horizon) ∧ ¬lifted (dust horizon)) :=
  ⟨strict_first,strict_middle,strict_lift⟩

theorem optimal_cost (P : Set Tape) (yes : ∀ a, runs (points a) → a ∈ P)
    (no : ∀ a, isolated (points a) → a ∉ P) : hard P ∧ ¬PiThree P :=
  separator P yes no

theorem complexity : SigmaThree {a | lifted (points a)} ∧
    hard {a | lifted (points a)} ∧ ¬ PiThree {a | lifted (points a)} :=
  lifted_complete

theorem late_example (F : ℕ → ℕ) (hf : Monotone F) :
    D_A (dust F) = Set.univ ∧ ∀ k t, ∃ R ≥ t, ∀ u,
      ¬test (trim (dust F) (u+R)) (u+F R) k R :=
  ⟨dust_full F,no_deadline hf⟩

theorem free_end (A : Set ℕ) :
    (∃ k, ∀ R, ∃ N, R < greedy (trim A R) N R k) ↔ HasBoundedGaps (D_A A) :=
  exact_formula A

end Erdos332.Quota.Law.Fixed.Inspection.Tail

#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.tol_iff
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.tol_trim
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.local_pass
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.invariant
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.enough
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.erdos_332
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.jump
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.cost_mono
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.mono_stripe
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.deeper
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.one
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.two
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.stronger
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.bad_chain
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.sufficient
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.stable_translated
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.translated_sound
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.stable_sound
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.local_test
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.same_trim
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.transfer
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.twice
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.packed
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.populated
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.one_level
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.spare
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.deficit
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.bucket
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.floor_eq
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.bucket_order
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.slot_mono
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.slot_lt_twice
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.block_inside
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.assemble
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.earliest
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.cut
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.has_point
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.divide
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.extract
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.by_blocks
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.weighted
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.simple_rule
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.finite_density
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.finite_prefix
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.narrow
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.last_gap
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.last_level
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.endpoint_rule
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.cheap
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.slack
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.fixed_mass
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.shifted_mass
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.all_positive
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.lift_stable
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.lift_sound
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.lift_transfer
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.finite_at
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.wait_closed
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.anchored_upper
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.eventual_upper
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.stable_upper
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.lifted_upper
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.reduce_fin
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.stairs_strict
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.stairs_valid
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.hole
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.cofinite_full
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.gate_gap
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.gate_strict
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.punched_cont
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.padded
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.full_differences
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.stopped
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.forced
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.realise
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.rising
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.exact_depth
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.exact
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.unconditional
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.miss
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.greedy_step
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.greedy_strict
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.earliest_path
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.scanner
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.fast
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.all_radii
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.all_translates
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.band
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.band_gap
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.unique_band
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.continuous_family
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.fixed_step
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.runs_positive
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.band_top
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.band_after
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.divergent
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.isolated_bad
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.separator
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.lifted_complete
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.omitted
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.excluded
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.different_cell
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.mask_displacement
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.mask_failure
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.mask_runs
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.cycle_count
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.cube_jump
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.thin_count
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.null_trace
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.sample_pass
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.sample_sparse
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.grid_strip
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.grid_depth
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.grid_three
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.grid_two
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.example_trim
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.example_three
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.post_rule
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.posts
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.edges
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.dust_full
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.one_site
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.sparse_window
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.three_valid
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.no_deadline
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.strict_lift
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.all_between
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.anchored_complete
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.eventual_complete
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.stable_complete
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.early_lower
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.original_density
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.Lift.proof
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.Lift.erdos_332
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.Lift.unchanged
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.exact_formula
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.anchored_same
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.superior
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.early_accept
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.previous_and_new
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.strict_first
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.strict_middle
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.enough_depth
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.cost_bound
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.endpoint
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.anchored_endpoint
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.quarter
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.exact_threshold
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.prefix_tail
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.stable_inspection
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.same_tail
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.first_variant
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.stable_cost
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.reviewer_example
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.equivalence
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.one_scan
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.dyadic
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.one_quarter
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.asymptotic
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.periodic_sharp
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.every_scale
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.inclusion
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.implication
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.sparse_input
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.strict_layers
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.optimal_cost
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.complexity
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.late_example
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Tail.free_end
