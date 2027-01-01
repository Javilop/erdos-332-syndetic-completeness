import BarDirect

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! Public statements. The numerical criterion at the question's
signature is in BarDirect. The general plan criterion is in BarSound.
The elementary criterion uses neither plans nor a choice of reference. -/

theorem integer_test (A : Set ℕ) :
    (∀ R, tolerance A R ≤ allowance (obstruction A R)) → HasBoundedGaps (D_A A) :=
  Direct.erdos_332 A

theorem finite_data (A B : Set ℕ) (R : ℕ)
    (h : ∀ i < (4*R^2+2)^3, i ∈ A ↔ i ∈ B) :
    obstruction A R = obstruction B R ∧ tolerance A R = tolerance B R := by
  apply local_numbers
  rw [horizon,anchor,spanTime,show (2*R)^2 = 4*R^2 by ring]
  exact h

theorem all_inputs :
    IsClosed {a : Tape | twoNumbers (points a)} ∧
    ∀ A B, A ⊆ B → twoNumbers A → twoNumbers B :=
  ⟨closed_twoNumbers,fun _ _ h ha => (scalar _).mp (simple_more h ((scalar _).mpr ha))⟩

theorem predicted (r : ℕ) (hr : 0 < r) (A : Set ℕ) (ha : twoNumbers A) :
    (∀ R ≥ allowance r, ¬stripe A (horizon R) r 1) → exactWidth A (allowance r) :=
  certificate ha hr

theorem attained (r : ℕ) (hr : 0 < r) :
    ∃ A : Set ℕ, twoNumbers A ∧ (∀ N, ¬stripe A N r 1) ∧
      (∀ R ≥ allowance r, obstruction A R = r ∧ tolerance A R = allowance r) ∧
      exactWidth A (allowance r) ∧ (∀ m < allowance r, ¬exactWidth A m) :=
  sharp_example r hr

theorem sparse (b : Tape) (A : Set ℕ) (h : traceSet b ⊆ A) :
    ∀ R, tolerance A R ≤ allowance (obstruction A R) :=
  (scalar A).mp (simple_more h (on_trace b))

theorem separation_by_width (K : ℕ → Set Tape) (m : ℕ → ℕ)
    (hc : ∀ j, IsClosed (K j)) (hm : ∀ j, 0 < m j)
    (hw : ∀ j, ∀ a ∈ K j, exactWidth (points a) (m j)) :
    Dense {b | D_A (traceSet b) = Set.univ ∧ twoNumbers (traceSet b) ∧
      ∀ j, tape (traceSet b) ∉ K j} :=
  no_cover K m hc hm hw

theorem outside_fixed :
    ∃ A : Set ℕ, D_A A = Set.univ ∧ twoNumbers A ∧ ¬ Fixed.erdos_332.answer A := by
  obtain ⟨A,h,ha,hn⟩ := simple_escapes
  exact ⟨A,h,(scalar A).mp ha,hn⟩

theorem plan_test (A : Set ℕ) :
    (∃ T : Plan, Primrec₂ T ∧ stops T ∧ passes T (tape A)) → HasBoundedGaps (D_A A) :=
  erdos_332 A

theorem compiled (P : Sensor) (h : Primrec₂ P) :
    Primrec₂ (table P) ∧ compiles P (table P) ∧
    (∀ a, holds P a → passes (table P) a) ∧
    (stops (table P) ↔ secure P) ∧ pending (table P) = floorTree P :=
  ⟨ptable h,computes P,fun _ => inherited (computes P),(normal (computes P)).symm,
    least_tree P⟩

theorem complete_for_classes (L : Set Tape) :
    (∃ K : Set Tape, refutable K ∧ (∀ a ∈ K, HasBoundedGaps (D_A (points a))) ∧ L ⊆ K) ↔
      ∃ T : Plan, Primrec₂ T ∧ stops T ∧ ∀ a ∈ L, passes T a :=
  same_schedule L

theorem bounded_classes (L : Set Tape) (i : ℕ) :
    (∃ K : Set Tape, refutable K ∧ (∀ a ∈ K, exactWidth (points a) (i+1)) ∧ L ⊆ K) ↔
      ∃ g : ℕ → ℕ, Computable g ∧ ∀ a ∈ L, explicit a i g :=
  exact_deadline L i

theorem complete_on_enumerable (A : Set ℕ) (he : REPred (fun n => n ∈ A)) :
    erdos_332.answer A ↔ HasBoundedGaps (D_A A) :=
  exact_re he

theorem surpasses {R : Rule} (he : effective R) (hp : atPrefix R)
    (hs : safeClosed R) (g : ℕ → ℕ) (hg : Computable g) :
    (∀ A, acceptsClosed R A → erdos_332.answer A) ∧
    ∃ A : Set ℕ, Computable (tape A) ∧ D_A A = Set.univ ∧
      erdos_332.answer A ∧ ¬acceptsClosed R A ∧
      ∃ x, A = harvest x ∧ ∀ j, floorAt g j (footprint x j) ≤ x j :=
  strictly_beyond he hp hs g hg

theorem optimal_finite (P : Sensor) (hp : Primrec₂ P) (m : ℕ) (hm : 0 < m) :
    (∃ T : Plan, Primrec₂ T ∧ finishes T m ∧ ∀ a, holds P a → passes T a) ↔
      ∀ a, holds P a → exactWidth (points a) m :=
  minimum P hp hm

theorem optimal_ordinal (W : Shape) (hw : tree W) (hc : Primrec W) (o : Ordinal.{0}) :
    (∃ T : Plan, Primrec₂ T ∧ below (pending T) o ∧
      ∀ a, holds (testTree W) a → passes T a) ↔ below (shapeTree W) o :=
  optimal_tree hw hc o

theorem validity (W : Shape) (hw : tree W) :
    secure (testTree W) ↔ Acc (child (shapeTree W)) [] :=
  tree_complete hw

end Erdos332.Quota.Law.Fixed.Inspection

#print axioms Erdos332.Quota.Law.Fixed.Inspection.snapshot_mem
#print axioms Erdos332.Quota.Law.Fixed.Inspection.snapshot_same
#print axioms Erdos332.Quota.Law.Fixed.Inspection.observed
#print axioms Erdos332.Quota.Law.Fixed.Inspection.reads_points
#print axioms Erdos332.Quota.Law.Fixed.Inspection.tape_points
#print axioms Erdos332.Quota.Law.Fixed.Inspection.points_tape
#print axioms Erdos332.Quota.Law.Fixed.Inspection.covers_more
#print axioms Erdos332.Quota.Law.Fixed.Inspection.now
#print axioms Erdos332.Quota.Law.Fixed.Inspection.later
#print axioms Erdos332.Quota.Law.Fixed.Inspection.by_deadline
#print axioms Erdos332.Quota.Law.Fixed.Inspection.success_mono
#print axioms Erdos332.Quota.Law.Fixed.Inspection.passes_more
#print axioms Erdos332.Quota.Law.Fixed.Inspection.all_depths
#print axioms Erdos332.Quota.Law.Fixed.Inspection.enough
#print axioms Erdos332.Quota.Law.Fixed.Inspection.erdos_332
#print axioms Erdos332.Quota.Law.Fixed.Inspection.closed_passes
#print axioms Erdos332.Quota.Law.Fixed.Inspection.asked
#print axioms Erdos332.Quota.Law.Fixed.Inspection.inherited
#print axioms Erdos332.Quota.Law.Fixed.Inspection.survives_less
#print axioms Erdos332.Quota.Law.Fixed.Inspection.compact_step
#print axioms Erdos332.Quota.Law.Fixed.Inspection.batch_exact
#print axioms Erdos332.Quota.Law.Fixed.Inspection.normal
#print axioms Erdos332.Quota.Law.Fixed.Inspection.listed
#print axioms Erdos332.Quota.Law.Fixed.Inspection.palInputs
#print axioms Erdos332.Quota.Law.Fixed.Inspection.psnapshot
#print axioms Erdos332.Quota.Law.Fixed.Inspection.inspection
#print axioms Erdos332.Quota.Law.Fixed.Inspection.subtape
#print axioms Erdos332.Quota.Law.Fixed.Inspection.negated
#print axioms Erdos332.Quota.Law.Fixed.Inspection.computes
#print axioms Erdos332.Quota.Law.Fixed.Inspection.ptrial
#print axioms Erdos332.Quota.Law.Fixed.Inspection.pinspect
#print axioms Erdos332.Quota.Law.Fixed.Inspection.ptable
#print axioms Erdos332.Quota.Law.Fixed.Inspection.compilation
#print axioms Erdos332.Quota.Law.Fixed.Inspection.preadPlan
#print axioms Erdos332.Quota.Law.Fixed.Inspection.read_one
#print axioms Erdos332.Quota.Law.Fixed.Inspection.reads_plan
#print axioms Erdos332.Quota.Law.Fixed.Inspection.normal_form
#print axioms Erdos332.Quota.Law.Fixed.Inspection.pbounded
#print axioms Erdos332.Quota.Law.Fixed.Inspection.left_small
#print axioms Erdos332.Quota.Law.Fixed.Inspection.truncate
#print axioms Erdos332.Quota.Law.Fixed.Inspection.standard
#print axioms Erdos332.Quota.Law.Fixed.Inspection.greatest
#print axioms Erdos332.Quota.Law.Fixed.Inspection.one
#print axioms Erdos332.Quota.Law.Fixed.Inspection.endpoint
#print axioms Erdos332.Quota.Law.Fixed.Inspection.explicit_width
#print axioms Erdos332.Quota.Law.Fixed.Inspection.explicit_lower
#print axioms Erdos332.Quota.Law.Fixed.Inspection.cdue
#print axioms Erdos332.Quota.Law.Fixed.Inspection.due_iff
#print axioms Erdos332.Quota.Law.Fixed.Inspection.effective_class
#print axioms Erdos332.Quota.Law.Fixed.Inspection.exact_deadline
#print axioms Erdos332.Quota.Law.Fixed.Inspection.single
#print axioms Erdos332.Quota.Law.Fixed.Inspection.fixed_receives
#print axioms Erdos332.Quota.Law.Fixed.Inspection.same_schedule
#print axioms Erdos332.Quota.Law.Fixed.Inspection.row_class
#print axioms Erdos332.Quota.Law.Fixed.Inspection.full_scope
#print axioms Erdos332.Quota.Law.Fixed.Inspection.decidable_class
#print axioms Erdos332.Quota.Law.Fixed.Inspection.strictly_beyond
#print axioms Erdos332.Quota.Law.Fixed.Inspection.pdemand
#print axioms Erdos332.Quota.Law.Fixed.Inspection.prescribed
#print axioms Erdos332.Quota.Law.Fixed.Inspection.wider
#print axioms Erdos332.Quota.Law.Fixed.Inspection.same_clock_supersets
#print axioms Erdos332.Quota.Law.Fixed.Inspection.exact_re
#print axioms Erdos332.Quota.Law.Fixed.Inspection.tick
#print axioms Erdos332.Quota.Law.Fixed.Inspection.hmono
#print axioms Erdos332.Quota.Law.Fixed.Inspection.hle
#print axioms Erdos332.Quota.Law.Fixed.Inspection.jumped
#print axioms Erdos332.Quota.Law.Fixed.Inspection.frozen_height
#print axioms Erdos332.Quota.Law.Fixed.Inspection.start_ge
#print axioms Erdos332.Quota.Law.Fixed.Inspection.full_trace
#print axioms Erdos332.Quota.Law.Fixed.Inspection.lattice
#print axioms Erdos332.Quota.Law.Fixed.Inspection.always_safe
#print axioms Erdos332.Quota.Law.Fixed.Inspection.lanes_safe
#print axioms Erdos332.Quota.Law.Fixed.Inspection.under_mono
#print axioms Erdos332.Quota.Law.Fixed.Inspection.under_eq
#print axioms Erdos332.Quota.Law.Fixed.Inspection.finite_path
#print axioms Erdos332.Quota.Law.Fixed.Inspection.check_point
#print axioms Erdos332.Quota.Law.Fixed.Inspection.monitor_ok
#print axioms Erdos332.Quota.Law.Fixed.Inspection.panchor
#print axioms Erdos332.Quota.Law.Fixed.Inspection.pmonitor
#print axioms Erdos332.Quota.Law.Fixed.Inspection.height_eq
#print axioms Erdos332.Quota.Law.Fixed.Inspection.causal_reach
#print axioms Erdos332.Quota.Law.Fixed.Inspection.pheight
#print axioms Erdos332.Quota.Law.Fixed.Inspection.preach
#print axioms Erdos332.Quota.Law.Fixed.Inspection.lanes_iff
#print axioms Erdos332.Quota.Law.Fixed.Inspection.switch_total
#print axioms Erdos332.Quota.Law.Fixed.Inspection.accepts_all
#print axioms Erdos332.Quota.Law.Fixed.Inspection.switch_answer
#print axioms Erdos332.Quota.Law.Fixed.Inspection.reach_small
#print axioms Erdos332.Quota.Law.Fixed.Inspection.across
#print axioms Erdos332.Quota.Law.Fixed.Inspection.anchors
#print axioms Erdos332.Quota.Law.Fixed.Inspection.distinct_slots
#print axioms Erdos332.Quota.Law.Fixed.Inspection.locked_gap
#print axioms Erdos332.Quota.Law.Fixed.Inspection.tape_cont
#print axioms Erdos332.Quota.Law.Fixed.Inspection.finish_agrees
#print axioms Erdos332.Quota.Law.Fixed.Inspection.finish_height
#print axioms Erdos332.Quota.Law.Fixed.Inspection.finish_misses
#print axioms Erdos332.Quota.Law.Fixed.Inspection.extend_dense
#print axioms Erdos332.Quota.Law.Fixed.Inspection.avoids_open
#print axioms Erdos332.Quota.Law.Fixed.Inspection.avoids_dense
#print axioms Erdos332.Quota.Law.Fixed.Inspection.separation
#print axioms Erdos332.Quota.Law.Fixed.Inspection.beyond_fixed
#print axioms Erdos332.Quota.Law.Fixed.Inspection.beyond_clocks
#print axioms Erdos332.Quota.Law.Fixed.Inspection.lower_fails
#print axioms Erdos332.Quota.Law.Fixed.Inspection.fails_step
#print axioms Erdos332.Quota.Law.Fixed.Inspection.fails_closed
#print axioms Erdos332.Quota.Law.Fixed.Inspection.unavoidable
#print axioms Erdos332.Quota.Law.Fixed.Inspection.least_tree
#print axioms Erdos332.Quota.Law.Fixed.Inspection.pending_parent
#print axioms Erdos332.Quota.Law.Fixed.Inspection.free_width
#print axioms Erdos332.Quota.Law.Fixed.Inspection.play_step
#print axioms Erdos332.Quota.Law.Fixed.Inspection.play_length
#print axioms Erdos332.Quota.Law.Fixed.Inspection.entry_play
#print axioms Erdos332.Quota.Law.Fixed.Inspection.stop_iff
#print axioms Erdos332.Quota.Law.Fixed.Inspection.node_step
#print axioms Erdos332.Quota.Law.Fixed.Inspection.path_of_inaccessible
#print axioms Erdos332.Quota.Law.Fixed.Inspection.no_chain
#print axioms Erdos332.Quota.Law.Fixed.Inspection.terminates
#print axioms Erdos332.Quota.Law.Fixed.Inspection.ranked
#print axioms Erdos332.Quota.Law.Fixed.Inspection.comparison
#print axioms Erdos332.Quota.Law.Fixed.Inspection.least_rank
#print axioms Erdos332.Quota.Law.Fixed.Inspection.rank_iff
#print axioms Erdos332.Quota.Law.Fixed.Inspection.causal_distance
#print axioms Erdos332.Quota.Law.Fixed.Inspection.snapshot_size
#print axioms Erdos332.Quota.Law.Fixed.Inspection.distance_small
#print axioms Erdos332.Quota.Law.Fixed.Inspection.pTree
#print axioms Erdos332.Quota.Law.Fixed.Inspection.input_iff
#print axioms Erdos332.Quota.Law.Fixed.Inspection.floor_iff
#print axioms Erdos332.Quota.Law.Fixed.Inspection.snapshot_step
#print axioms Erdos332.Quota.Law.Fixed.Inspection.previous
#print axioms Erdos332.Quota.Law.Fixed.Inspection.path_limit
#print axioms Erdos332.Quota.Law.Fixed.Inspection.apart
#print axioms Erdos332.Quota.Law.Fixed.Inspection.excluded
#print axioms Erdos332.Quota.Law.Fixed.Inspection.visit_step
#print axioms Erdos332.Quota.Law.Fixed.Inspection.decode
#print axioms Erdos332.Quota.Law.Fixed.Inspection.attainable
#print axioms Erdos332.Quota.Law.Fixed.Inspection.floor_lower
#print axioms Erdos332.Quota.Law.Fixed.Inspection.visited_unique
#print axioms Erdos332.Quota.Law.Fixed.Inspection.reach_level
#print axioms Erdos332.Quota.Law.Fixed.Inspection.constrains
#print axioms Erdos332.Quota.Law.Fixed.Inspection.sits
#print axioms Erdos332.Quota.Law.Fixed.Inspection.populated
#print axioms Erdos332.Quota.Law.Fixed.Inspection.follows
#print axioms Erdos332.Quota.Law.Fixed.Inspection.pool_finite
#print axioms Erdos332.Quota.Law.Fixed.Inspection.finite_top
#print axioms Erdos332.Quota.Law.Fixed.Inspection.floor_upper
#print axioms Erdos332.Quota.Law.Fixed.Inspection.exact_rank
#print axioms Erdos332.Quota.Law.Fixed.Inspection.tree_complete
#print axioms Erdos332.Quota.Law.Fixed.Inspection.optimal_tree
#print axioms Erdos332.Quota.Law.Fixed.Inspection.dead_prefix
#print axioms Erdos332.Quota.Law.Fixed.Inspection.finite_height
#print axioms Erdos332.Quota.Law.Fixed.Inspection.minimum
#print axioms Erdos332.Quota.Law.Fixed.Inspection.span_ge
#print axioms Erdos332.Quota.Law.Fixed.Inspection.allot
#print axioms Erdos332.Quota.Law.Fixed.Inspection.stripe_more
#print axioms Erdos332.Quota.Law.Fixed.Inspection.simple_more
#print axioms Erdos332.Quota.Law.Fixed.Inspection.frequent_stripe
#print axioms Erdos332.Quota.Law.Fixed.Inspection.numerical
#print axioms Erdos332.Quota.Law.Fixed.Inspection.elementary
#print axioms Erdos332.Quota.Law.Fixed.Inspection.base_mono
#print axioms Erdos332.Quota.Law.Fixed.Inspection.base_end
#print axioms Erdos332.Quota.Law.Fixed.Inspection.slot_band
#print axioms Erdos332.Quota.Law.Fixed.Inspection.slot_lt
#print axioms Erdos332.Quota.Law.Fixed.Inspection.slot_order
#print axioms Erdos332.Quota.Law.Fixed.Inspection.shell_row
#print axioms Erdos332.Quota.Law.Fixed.Inspection.finite_jump
#print axioms Erdos332.Quota.Law.Fixed.Inspection.early_full
#print axioms Erdos332.Quota.Law.Fixed.Inspection.flat_run
#print axioms Erdos332.Quota.Law.Fixed.Inspection.quiet
#print axioms Erdos332.Quota.Law.Fixed.Inspection.index_le
#print axioms Erdos332.Quota.Law.Fixed.Inspection.multiple
#print axioms Erdos332.Quota.Law.Fixed.Inspection.quiet_gain
#print axioms Erdos332.Quota.Law.Fixed.Inspection.late
#print axioms Erdos332.Quota.Law.Fixed.Inspection.on_trace
#print axioms Erdos332.Quota.Law.Fixed.Inspection.all_lanes
#print axioms Erdos332.Quota.Law.Fixed.Inspection.no_closed_bounds
#print axioms Erdos332.Quota.Law.Fixed.Inspection.simple_escapes
#print axioms Erdos332.Quota.Law.Fixed.Inspection.bigger
#print axioms Erdos332.Quota.Law.Fixed.Inspection.allot_mono
#print axioms Erdos332.Quota.Law.Fixed.Inspection.miss_exists
#print axioms Erdos332.Quota.Law.Fixed.Inspection.pass_exists
#print axioms Erdos332.Quota.Law.Fixed.Inspection.ranges
#print axioms Erdos332.Quota.Law.Fixed.Inspection.scalar
#print axioms Erdos332.Quota.Law.Fixed.Inspection.local_stripe
#print axioms Erdos332.Quota.Law.Fixed.Inspection.local_numbers
#print axioms Erdos332.Quota.Law.Fixed.Inspection.size_needed
#print axioms Erdos332.Quota.Law.Fixed.Inspection.steps
#print axioms Erdos332.Quota.Law.Fixed.Inspection.grew
#print axioms Erdos332.Quota.Law.Fixed.Inspection.roomy
#print axioms Erdos332.Quota.Law.Fixed.Inspection.margin
#print axioms Erdos332.Quota.Law.Fixed.Inspection.fit_inside
#print axioms Erdos332.Quota.Law.Fixed.Inspection.minimum_span
#print axioms Erdos332.Quota.Law.Fixed.Inspection.short_success
#print axioms Erdos332.Quota.Law.Fixed.Inspection.wide_apart
#print axioms Erdos332.Quota.Law.Fixed.Inspection.over
#print axioms Erdos332.Quota.Law.Fixed.Inspection.fail_small
#print axioms Erdos332.Quota.Law.Fixed.Inspection.obstruction_extreme
#print axioms Erdos332.Quota.Law.Fixed.Inspection.tight
#print axioms Erdos332.Quota.Law.Fixed.Inspection.long_success
#print axioms Erdos332.Quota.Law.Fixed.Inspection.extreme_pass
#print axioms Erdos332.Quota.Law.Fixed.Inspection.extreme_width
#print axioms Erdos332.Quota.Law.Fixed.Inspection.extreme_numbers
#print axioms Erdos332.Quota.Law.Fixed.Inspection.closed_twoNumbers
#print axioms Erdos332.Quota.Law.Fixed.Inspection.certificate
#print axioms Erdos332.Quota.Law.Fixed.Inspection.sharp_example
#print axioms Erdos332.Quota.Law.Fixed.Inspection.no_cover
#print axioms Erdos332.Quota.Law.Fixed.Inspection.Direct.erdos_332
#print axioms Erdos332.Quota.Law.Fixed.Inspection.integer_test
#print axioms Erdos332.Quota.Law.Fixed.Inspection.finite_data
#print axioms Erdos332.Quota.Law.Fixed.Inspection.all_inputs
#print axioms Erdos332.Quota.Law.Fixed.Inspection.predicted
#print axioms Erdos332.Quota.Law.Fixed.Inspection.attained
#print axioms Erdos332.Quota.Law.Fixed.Inspection.sparse
#print axioms Erdos332.Quota.Law.Fixed.Inspection.separation_by_width
#print axioms Erdos332.Quota.Law.Fixed.Inspection.outside_fixed
#print axioms Erdos332.Quota.Law.Fixed.Inspection.plan_test
#print axioms Erdos332.Quota.Law.Fixed.Inspection.compiled
#print axioms Erdos332.Quota.Law.Fixed.Inspection.complete_for_classes
#print axioms Erdos332.Quota.Law.Fixed.Inspection.bounded_classes
#print axioms Erdos332.Quota.Law.Fixed.Inspection.complete_on_enumerable
#print axioms Erdos332.Quota.Law.Fixed.Inspection.surpasses
#print axioms Erdos332.Quota.Law.Fixed.Inspection.optimal_finite
#print axioms Erdos332.Quota.Law.Fixed.Inspection.optimal_ordinal
#print axioms Erdos332.Quota.Law.Fixed.Inspection.validity
