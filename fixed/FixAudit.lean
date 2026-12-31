import FixIssue

/-! Public statements. 'lower' requires eventual success, 'upper'
requires infinitely many successes. Neither has a reference parameter.
The lower condition is given at the pinned signature in FixTopology. -/
namespace Erdos332.Quota.Law.Fixed
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

theorem sufficient_for_all (A : Set ℕ) :
    (∃ m : ℕ, 0 < m ∧ ∃ k, ∀ t ≥ k, ∃ c, issued t c ∧
      ∀ s ∈ bank (t+1) c, (m+1)*s.length ≤ 2*price m*count (tape A) s) →
        HasBoundedGaps (D_A A) :=
  erdos_332 A

theorem width_for_all (A : Set ℕ) (m : ℕ) (hm : 0 < m) (h : upper (tape A) m) :
    ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+(m : ℤ) :=
  upper_bound (tape_reads _) hm h

theorem preassigned :
    Primrec receipt ∧ Primrec₂ bank ∧ ∀ t : ℕ, (∃ U, ∀ c, issued t c → c ≤ U) ∧
      ∀ c, issued t c ↔ ∃ r, receipt (t,c,r) = true :=
  ⟨preceipt,pbank,fun t => ⟨finite_column t,receipt_exact t⟩⟩

theorem complexity :
    (∀ m t, IsClopen {a : Tape | hit a m t}) ∧ (∀ i, IsClosed (tailClass i)) ∧
      {a | condition a} = ⋃ i, tailClass i :=
  ⟨column_clopen,countable_closed⟩

theorem continuous_reduction : Continuous (fun b => tape (divisibility b)) ∧
    ∀ b, erdos_332.answer (divisibility b) ↔ ∃ k, ∀ j ≥ k, b j = false :=
  fin_reduction

theorem enumerated (A : Set ℕ) (ha : REPred (fun n => n ∈ A)) :
    (erdos_332.answer A ↔ HasBoundedGaps (D_A A)) ∧ ∀ m : ℕ,
    (lower (tape A) m ↔ target A m) ∧ (upper (tape A) m ↔ target A m) :=
  ⟨sufficient_re ha,exact_re_limits ha⟩

theorem laws {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Set ℕ) (hl : positiveLaw μ X) :
    ∀ᵐ w ∂μ, ∀ m : ℕ, (lower (tape (X w)) m ↔ target (X w) m) ∧
      (upper (tape (X w)) m ↔ target (X w) m) :=
  almost_every hl

theorem rate {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Set ℕ) (hl : positiveLaw μ X) (m : ℕ) :
    ∃ K : ℕ, ∀ t ≥ K, μ (qualified X m \ insured X m t) ≤ (2⁻¹ : ℝ≥0∞)^t :=
  loss_event hl m

theorem prefix_obstruction (R : Rule) (hs : safeClosed R) (he : effective R)
    (hp : atPrefix R) (g : ℕ → ℕ) (hg : Computable g) :
    ∃ A : Set ℕ, Computable (tape A) ∧ D_A A = Set.univ ∧ ¬acceptsClosed R A ∧
      ∃ x, A = harvest x ∧ ∀ j, floorAt g j (footprint x j) ≤ x j :=
  diagonal hs he hp hg

theorem fixed_stream : Primrec row ∧ (∀ A, majorityAt row (tape A) → HasBoundedGaps (D_A A)) ∧
    ∀ A ∈ maximal, ∀ m : ℕ, 0 < m →
      (scores row (tape A) m ↔ exactWidth A m) ∧
      (upper (tape A) m ↔ exactWidth A m) :=
  ⟨prow,fixed_rule,fun _ ha _ hm => ⟨(positive_exact ha hm).1,upper_maximal ha hm⟩⟩

theorem escape_cost : (∀ t, ∃ N, ∀ n ≥ N, ∀ i ∈ (row n).flatten, t < i) ∧
    ∀ f, escapes f → ¬Computable f :=
  ⟨eventually_escapes,fun _ h => non_effective h⟩

theorem positive_input (A : Set ℕ) : (capturable {B | projection B A} ↔ A ∈ maximal) ∧
    (exactOn {B | projection B A} ↔ A ∈ maximal) :=
  universal

theorem greatest_class : downward maximal ∧ exactOn maximal ∧
    ∀ C : Family, downward C → capturable C → C ⊆ maximal :=
  largest

theorem iff_nonhalting (C : Family) (hc : downward C) :
    (capturable C ↔ nonhalting ∉ C) ∧ (exactOn C ↔ nonhalting ∉ C) :=
  classification hc

theorem negative_inputs (R : Rule) (hm : upward R) (hl : localRule R)
    (hs : reliable R) (he : effective R) (g : ℕ → ℕ) (hg : Computable g) :
    ∃ A : Set ℕ, negativeExample R g A ∧ projection nonhalting A ∧
      projection A nonhalting ∧ ¬REPred (fun n => n ∈ A) :=
  dual_obstruction hm hl hs he hg

end Erdos332.Quota.Law.Fixed

#print axioms Erdos332.Quota.Law.Fixed.seen_witness
#print axioms Erdos332.Quota.Law.Fixed.seen_mono
#print axioms Erdos332.Quota.Law.Fixed.seen_stop
#print axioms Erdos332.Quota.Law.Fixed.ping_iff
#print axioms Erdos332.Quota.Law.Fixed.releasing
#print axioms Erdos332.Quota.Law.Fixed.ping_unique
#print axioms Erdos332.Quota.Law.Fixed.load
#print axioms Erdos332.Quota.Law.Fixed.slot
#print axioms Erdos332.Quota.Law.Fixed.positive_rank
#print axioms Erdos332.Quota.Law.Fixed.join_bound
#print axioms Erdos332.Quota.Law.Fixed.later
#print axioms Erdos332.Quota.Law.Fixed.fixed_sound
#print axioms Erdos332.Quota.Law.Fixed.widen
#print axioms Erdos332.Quota.Law.Fixed.missed
#print axioms Erdos332.Quota.Law.Fixed.reduction
#print axioms Erdos332.Quota.Law.Fixed.exact_at
#print axioms Erdos332.Quota.Law.Fixed.fixed_rule
#print axioms Erdos332.Quota.Law.Fixed.collect
#print axioms Erdos332.Quota.Law.Fixed.loops
#print axioms Erdos332.Quota.Law.Fixed.pleft
#print axioms Erdos332.Quota.Law.Fixed.pright
#print axioms Erdos332.Quota.Law.Fixed.pafter
#print axioms Erdos332.Quota.Law.Fixed.psites
#print axioms Erdos332.Quota.Law.Fixed.pstrip
#print axioms Erdos332.Quota.Law.Fixed.pblock
#print axioms Erdos332.Quota.Law.Fixed.pcell
#print axioms Erdos332.Quota.Law.Fixed.ppack
#print axioms Erdos332.Quota.Law.Fixed.pbank
#print axioms Erdos332.Quota.Law.Fixed.pseen
#print axioms Erdos332.Quota.Law.Fixed.pping
#print axioms Erdos332.Quota.Law.Fixed.pfired
#print axioms Erdos332.Quota.Law.Fixed.prank
#print axioms Erdos332.Quota.Law.Fixed.pvalue
#print axioms Erdos332.Quota.Law.Fixed.prow
#print axioms Erdos332.Quota.Law.Fixed.enumerator
#print axioms Erdos332.Quota.Law.Fixed.approx_iff
#print axioms Erdos332.Quota.Law.Fixed.correct
#print axioms Erdos332.Quota.Law.Fixed.eventually_right
#print axioms Erdos332.Quota.Law.Fixed.overList
#print axioms Erdos332.Quota.Law.Fixed.count_le
#print axioms Erdos332.Quota.Law.Fixed.at_stage
#print axioms Erdos332.Quota.Law.Fixed.papprox
#print axioms Erdos332.Quota.Law.Fixed.pcount
#print axioms Erdos332.Quota.Law.Fixed.ptest
#print axioms Erdos332.Quota.Law.Fixed.pattempt
#print axioms Erdos332.Quota.Law.Fixed.completes
#print axioms Erdos332.Quota.Law.Fixed.bound
#print axioms Erdos332.Quota.Law.Fixed.notime
#print axioms Erdos332.Quota.Law.Fixed.computable_choice
#print axioms Erdos332.Quota.Law.Fixed.coverage
#print axioms Erdos332.Quota.Law.Fixed.exact_re
#print axioms Erdos332.Quota.Law.Fixed.criterion_re
#print axioms Erdos332.Quota.Law.Fixed.eventually_escapes
#print axioms Erdos332.Quota.Law.Fixed.first_probe
#print axioms Erdos332.Quota.Law.Fixed.decodes
#print axioms Erdos332.Quota.Law.Fixed.non_effective
#print axioms Erdos332.Quota.Law.Fixed.footprint_succ
#print axioms Erdos332.Quota.Law.Fixed.footprint_eq
#print axioms Erdos332.Quota.Law.Fixed.moves_right
#print axioms Erdos332.Quota.Law.Fixed.path_mono
#print axioms Erdos332.Quota.Law.Fixed.from_index
#print axioms Erdos332.Quota.Law.Fixed.settles
#print axioms Erdos332.Quota.Law.Fixed.prefix_settles
#print axioms Erdos332.Quota.Law.Fixed.converges
#print axioms Erdos332.Quota.Law.Fixed.final_prefix
#print axioms Erdos332.Quota.Law.Fixed.silence
#print axioms Erdos332.Quota.Law.Fixed.as_extend
#print axioms Erdos332.Quota.Law.Fixed.root_step
#print axioms Erdos332.Quota.Law.Fixed.root_mono
#print axioms Erdos332.Quota.Law.Fixed.in_footprint
#print axioms Erdos332.Quota.Law.Fixed.roots_index
#print axioms Erdos332.Quota.Law.Fixed.harvest_full
#print axioms Erdos332.Quota.Law.Fixed.short
#print axioms Erdos332.Quota.Law.Fixed.backwards
#print axioms Erdos332.Quota.Law.Fixed.absent_iff
#print axioms Erdos332.Quota.Law.Fixed.deletion
#print axioms Erdos332.Quota.Law.Fixed.range_map
#print axioms Erdos332.Quota.Law.Fixed.pgetSite
#print axioms Erdos332.Quota.Law.Fixed.pgap
#print axioms Erdos332.Quota.Law.Fixed.pfoot
#print axioms Erdos332.Quota.Law.Fixed.cstep
#print axioms Erdos332.Quota.Law.Fixed.read_table
#print axioms Erdos332.Quota.Law.Fixed.next_table
#print axioms Erdos332.Quota.Law.Fixed.ctable
#print axioms Erdos332.Quota.Law.Fixed.pcontains
#print axioms Erdos332.Quota.Law.Fixed.contains_mem
#print axioms Erdos332.Quota.Law.Fixed.re_search
#print axioms Erdos332.Quota.Law.Fixed.cpath
#print axioms Erdos332.Quota.Law.Fixed.cabsent
#print axioms Erdos332.Quota.Law.Fixed.negative
#print axioms Erdos332.Quota.Law.Fixed.refuse_iff
#print axioms Erdos332.Quota.Law.Fixed.far
#print axioms Erdos332.Quota.Law.Fixed.calm_refuse
#print axioms Erdos332.Quota.Law.Fixed.spacing
#print axioms Erdos332.Quota.Law.Fixed.no_gain
#print axioms Erdos332.Quota.Law.Fixed.defeats
#print axioms Erdos332.Quota.Law.Fixed.pextend
#print axioms Erdos332.Quota.Law.Fixed.crefuse
#print axioms Erdos332.Quota.Law.Fixed.co_re_obstruction
#print axioms Erdos332.Quota.Law.Fixed.finite_tape
#print axioms Erdos332.Quota.Law.Fixed.ptryPanel
#print axioms Erdos332.Quota.Law.Fixed.effective_frozen
#print axioms Erdos332.Quota.Law.Fixed.library_fails
#print axioms Erdos332.Quota.Law.Fixed.row_fails
#print axioms Erdos332.Quota.Law.Fixed.pwitness
#print axioms Erdos332.Quota.Law.Fixed.wins_finite
#print axioms Erdos332.Quota.Law.Fixed.project_failure
#print axioms Erdos332.Quota.Law.Fixed.positive_exact
#print axioms Erdos332.Quota.Law.Fixed.positive_criterion
#print axioms Erdos332.Quota.Law.Fixed.singletons
#print axioms Erdos332.Quota.Law.Fixed.preimage_nonhalting
#print axioms Erdos332.Quota.Law.Fixed.sufficient
#print axioms Erdos332.Quota.Law.Fixed.captures
#print axioms Erdos332.Quota.Law.Fixed.obstruction
#print axioms Erdos332.Quota.Law.Fixed.classification
#print axioms Erdos332.Quota.Law.Fixed.passemble
#print axioms Erdos332.Quota.Law.Fixed.ledger_iff
#print axioms Erdos332.Quota.Law.Fixed.projection_trans
#print axioms Erdos332.Quota.Law.Fixed.downward_maximal
#print axioms Erdos332.Quota.Law.Fixed.largest
#print axioms Erdos332.Quota.Law.Fixed.pcheckReceipt
#print axioms Erdos332.Quota.Law.Fixed.receipt_iff
#print axioms Erdos332.Quota.Law.Fixed.re_closed
#print axioms Erdos332.Quota.Law.Fixed.non_re
#print axioms Erdos332.Quota.Law.Fixed.re_member
#print axioms Erdos332.Quota.Law.Fixed.universal
#print axioms Erdos332.Quota.Law.Fixed.combined_up
#print axioms Erdos332.Quota.Law.Fixed.combined_local
#print axioms Erdos332.Quota.Law.Fixed.combined_rel
#print axioms Erdos332.Quota.Law.Fixed.combined_eff
#print axioms Erdos332.Quota.Law.Fixed.dual_obstruction
#print axioms Erdos332.Quota.Law.Fixed.finite_column
#print axioms Erdos332.Quota.Law.Fixed.recorded
#print axioms Erdos332.Quota.Law.Fixed.upper_from
#print axioms Erdos332.Quota.Law.Fixed.upper_of_lower
#print axioms Erdos332.Quota.Law.Fixed.upper_bound
#print axioms Erdos332.Quota.Law.Fixed.lower_bound
#print axioms Erdos332.Quota.Law.Fixed.upper_maximal
#print axioms Erdos332.Quota.Law.Fixed.code_for
#print axioms Erdos332.Quota.Law.Fixed.grant
#print axioms Erdos332.Quota.Law.Fixed.dominates
#print axioms Erdos332.Quota.Law.Fixed.dominated
#print axioms Erdos332.Quota.Law.Fixed.lower_re
#print axioms Erdos332.Quota.Law.Fixed.upper_infinite
#print axioms Erdos332.Quota.Law.Fixed.exact_re_limits
#print axioms Erdos332.Quota.Law.Fixed.cylinder
#print axioms Erdos332.Quota.Law.Fixed.open_local
#print axioms Erdos332.Quota.Law.Fixed.one_clopen
#print axioms Erdos332.Quota.Law.Fixed.column_clopen
#print axioms Erdos332.Quota.Law.Fixed.tail_closed
#print axioms Erdos332.Quota.Law.Fixed.countable_closed
#print axioms Erdos332.Quota.Law.Fixed.erdos_332
#print axioms Erdos332.Quota.Law.Fixed.sufficient_re
#print axioms Erdos332.Quota.Law.Fixed.sparse_reject
#print axioms Erdos332.Quota.Law.Fixed.builds
#print axioms Erdos332.Quota.Law.Fixed.cbuild
#print axioms Erdos332.Quota.Law.Fixed.harvest_mem
#print axioms Erdos332.Quota.Law.Fixed.computable_harvest
#print axioms Erdos332.Quota.Law.Fixed.starts_far
#print axioms Erdos332.Quota.Law.Fixed.locked
#print axioms Erdos332.Quota.Law.Fixed.diagonal
#print axioms Erdos332.Quota.Law.Fixed.no_effective_version
#print axioms Erdos332.Quota.Law.Fixed.monotone_lower
#print axioms Erdos332.Quota.Law.Fixed.re_grid
#print axioms Erdos332.Quota.Law.Fixed.grid_width
#print axioms Erdos332.Quota.Law.Fixed.divisible_limit
#print axioms Erdos332.Quota.Law.Fixed.divisible_only
#print axioms Erdos332.Quota.Law.Fixed.divisible_continuous
#print axioms Erdos332.Quota.Law.Fixed.fin_reduction
#print axioms Erdos332.Quota.Law.Fixed.re_compose
#print axioms Erdos332.Quota.Law.Fixed.find_when
#print axioms Erdos332.Quota.Law.Fixed.pbill
#print axioms Erdos332.Quota.Law.Fixed.pinvoice
#print axioms Erdos332.Quota.Law.Fixed.pmenu
#print axioms Erdos332.Quota.Law.Fixed.menu_iff
#print axioms Erdos332.Quota.Law.Fixed.menu_mono
#print axioms Erdos332.Quota.Law.Fixed.menu_success
#print axioms Erdos332.Quota.Law.Fixed.menu_exists
#print axioms Erdos332.Quota.Law.Fixed.pstake
#print axioms Erdos332.Quota.Law.Fixed.measurable_event
#print axioms Erdos332.Quota.Law.Fixed.insurer
#print axioms Erdos332.Quota.Law.Fixed.dyadic
#print axioms Erdos332.Quota.Law.Fixed.issued_covers
#print axioms Erdos332.Quota.Law.Fixed.loss_finite
#print axioms Erdos332.Quota.Law.Fixed.loss_event
#print axioms Erdos332.Quota.Law.Fixed.eventual_hit
#print axioms Erdos332.Quota.Law.Fixed.almost_every
#print axioms Erdos332.Quota.Law.Fixed.probability_criterion
#print axioms Erdos332.Quota.Law.Fixed.ptickets
#print axioms Erdos332.Quota.Law.Fixed.ppay
#print axioms Erdos332.Quota.Law.Fixed.preceipt
#print axioms Erdos332.Quota.Law.Fixed.receipt_exact
#print axioms Erdos332.Quota.Law.Fixed.sufficient_for_all
#print axioms Erdos332.Quota.Law.Fixed.width_for_all
#print axioms Erdos332.Quota.Law.Fixed.preassigned
#print axioms Erdos332.Quota.Law.Fixed.complexity
#print axioms Erdos332.Quota.Law.Fixed.continuous_reduction
#print axioms Erdos332.Quota.Law.Fixed.enumerated
#print axioms Erdos332.Quota.Law.Fixed.laws
#print axioms Erdos332.Quota.Law.Fixed.rate
#print axioms Erdos332.Quota.Law.Fixed.prefix_obstruction
#print axioms Erdos332.Quota.Law.Fixed.fixed_stream
#print axioms Erdos332.Quota.Law.Fixed.escape_cost
#print axioms Erdos332.Quota.Law.Fixed.positive_input
#print axioms Erdos332.Quota.Law.Fixed.greatest_class
#print axioms Erdos332.Quota.Law.Fixed.iff_nonhalting
#print axioms Erdos332.Quota.Law.Fixed.negative_inputs
