import QuotaSlots

/-! Public statements. See QUOTAS.pdf for the ordinary liminf interpretation,
the explicit continuous reduction and the separate written weighted result. -/
namespace Erdos332.Quota
set_option autoImplicit false

theorem single_profile (e L : ℕ → ℕ) (he : StrictMono e) (T : Set ℕ)
    (ht : positive T) :
    fits e L T ↔ ∃ B, B ⊆ Set.range e ∧ meets e L B ∧ avoids B T :=
  profile he ht

theorem all_profiles (e L : ℕ → ℕ) (he : StrictMono e) :
    passes e L ↔ ∀ A, meets e L A → HasBoundedGaps (D_A A) :=
  classification he L

theorem one_width (e L : ℕ → ℕ) (he : StrictMono e) (m : ℕ) (hm : 0 < m) :
    passesAt e L m ↔ ∀ A, meets e L A → exactWidth A m :=
  fixed_classification he L hm

theorem sharp_half (e : ℕ → ℕ) (he : StrictMono e) (m : ℕ) (hm : 0 < m) :
    halfTest e m ↔ ∀ B, majority e B → exactWidth B m :=
  cap_equivalence he hm

theorem cover_at_width (A : Set ℕ) (m : ℕ) (hm : 0 < m) :
    (∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+(m : ℤ)) ↔
      ∃ e, StrictMono e ∧ halfTest e m ∧ majority e A :=
  complete_width A hm

theorem main_question (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) :=
  erdos_332 A

theorem full_cover (A : Set ℕ) : erdos_332.answer A ↔ HasBoundedGaps (D_A A) :=
  exhaustive A

theorem graph_test (G : Graph) (e : ℕ → ℕ) (he : emitter e G) :
    controls G ↔ ∀ A, majority e A → HasBoundedGaps (D_A A) :=
  graph_criterion he

theorem uniform_test (G : Graph) (e : ℕ → ℕ) (he : emitter e G) (m : ℕ) (hm : 0 < m) :
    (∀ z : ℕ, 0 < z → ¬independent G (Set.Ico z (z+m))) ↔
      ∀ A, majority e A → exactWidth A m :=
  graph_width he hm

theorem attainable (G : Graph) (e : ℕ → ℕ) (he : emitter e G) (hg : available G)
    (T : Set ℕ) (ht : positive T) :
    independent G T ↔ ∃ A, A ⊆ Set.range e ∧ majority e A ∧
      (∀ j, hits (e ⁻¹' A) (4*j) = 3*j) ∧ missing A = T :=
  graph_range he hg ht

theorem exact_threshold (G : Graph) (e : ℕ → ℕ) (he : emitter e G) :
    ∃ B, B ⊆ Set.range e ∧ (∀ j, hits (e ⁻¹' B) (2*j) = j) ∧
      ¬HasBoundedGaps (D_A B) :=
  half_failure he

theorem no_uniform_width (g : ℕ → ℕ) :
    ∃ e, emitter e palette ∧ (∀ i, g i ≤ e i) ∧
      (∀ A, majority e A → HasBoundedGaps (D_A A)) ∧
      ∀ n : ℕ, ∃ A, A ⊆ Set.range e ∧ majority e A ∧
        (∀ j, hits (e ⁻¹' A) (4*j) = 3*j) ∧ leastAt A (n+1) :=
  palette_example g

theorem clique_obstruction (G : Graph) (g : ℕ → ℕ) :
    ∃ e, emitter e (code G) ∧ (∀ i, g i ≤ e i) ∧
      ((∀ A, majority e A → HasBoundedGaps (D_A A)) ↔ ¬clique G) ∧
      ((∀ A, meets e (quota 2) A → HasBoundedGaps (D_A A)) ↔ ¬clique G) :=
  reduction G g

theorem variable_positions (e L : ℕ → ℕ) (he : StrictMono e) :
    passes e L ↔ ∀ B, flexible e L B → HasBoundedGaps (D_A B) :=
  moving_classification he L

theorem mobile_graph (G : Graph) (e : ℕ → ℕ) (he : emitter e G) :
    controls G ↔ ∀ B, mobileMajority e B → HasBoundedGaps (D_A B) :=
  flexible_rule he

theorem one_absolute_rule (g : ℕ → ℕ) :
    ∃ e, emitter e palette ∧ (∀ i, g i ≤ e i) ∧
      (∀ B, mobileMajority e B → HasBoundedGaps (D_A B)) ∧
      ∀ n : ℕ, ∃ B, B ⊆ Set.range e ∧ majority e B ∧
        (∀ j, hits (e ⁻¹' B) (4*j) = 3*j) ∧ leastAt B (n+1) :=
  one_sampler g

theorem robust_clique (H : Graph) (g : ℕ → ℕ) :
    ∃ e, emitter e (code H) ∧ (∀ i, g i ≤ e i) ∧
      ((∀ B, mobileMajority e B → HasBoundedGaps (D_A B)) ↔ ¬clique H) ∧
      ((∀ B, flexible e (quota 2) B → HasBoundedGaps (D_A B)) ↔ ¬clique H) :=
  flexible_reduction H g

theorem complete_movable (A : Set ℕ) : movable A ↔ HasBoundedGaps (D_A A) :=
  all_inputs A

theorem arbitrary_objective {ι : Type*} (E L : ι → ℕ → ℕ) (he : ∀ i, StrictMono (E i))
    (Q : (ι → Set ℕ) → Prop) (hq : Monotone Q) :
    goalTest E L Q ↔ ∀ A : ι → Set ℕ, (∀ i, moved (E i) (L i) (A i)) →
      Q (fun i => recurrent (A i)) :=
  all_moves E L he Q hq

theorem single_preservation (A : Set ℕ) :
    ∃ e L : ℕ → ℕ, StrictMono e ∧ meets e L A ∧
      (∀ T, fits e L T → recurrent A ⊆ survives T) :=
  preserving A

theorem all_goals {ι : Type*} (Q : (ι → Set ℕ) → Prop) (hq : Monotone Q)
    (A : ι → Set ℕ) :
    Q (fun i => recurrent (A i)) ↔ ∃ E L : ι → ℕ → ℕ,
      (∀ i, StrictMono (E i)) ∧ goalTest E L Q ∧ (∀ i, moved (E i) (L i) (A i)) :=
  universal Q hq A

end Erdos332.Quota

#print axioms Erdos332.Quota.hits_split
#print axioms Erdos332.Quota.hits_mono
#print axioms Erdos332.Quota.hits_loss
#print axioms Erdos332.Quota.hits_full
#print axioms Erdos332.Quota.enough
#print axioms Erdos332.Quota.cube
#print axioms Erdos332.Quota.schedule
#print axioms Erdos332.Quota.choose_marks
#print axioms Erdos332.Quota.single_cell
#print axioms Erdos332.Quota.pullback
#print axioms Erdos332.Quota.no_tail
#print axioms Erdos332.Quota.one_block
#print axioms Erdos332.Quota.at_edge
#print axioms Erdos332.Quota.track
#print axioms Erdos332.Quota.small_error
#print axioms Erdos332.Quota.shrink
#print axioms Erdos332.Quota.realize
#print axioms Erdos332.Quota.cutoff
#print axioms Erdos332.Quota.finite_test
#print axioms Erdos332.Quota.profile
#print axioms Erdos332.Quota.symmetry
#print axioms Erdos332.Quota.width_zero
#print axioms Erdos332.Quota.unsigned
#print axioms Erdos332.Quota.obstruction
#print axioms Erdos332.Quota.sufficient
#print axioms Erdos332.Quota.classification
#print axioms Erdos332.Quota.fixed_classification
#print axioms Erdos332.Quota.start_strict
#print axioms Erdos332.Quota.tick_block
#print axioms Erdos332.Quota.pairs_of_width
#print axioms Erdos332.Quota.threading
#print axioms Erdos332.Quota.grid_exists
#print axioms Erdos332.Quota.quota_bound
#print axioms Erdos332.Quota.margin
#print axioms Erdos332.Quota.quota_iff
#print axioms Erdos332.Quota.cap_implies
#print axioms Erdos332.Quota.cap_needed
#print axioms Erdos332.Quota.cap_equivalence
#print axioms Erdos332.Quota.one_of_two
#print axioms Erdos332.Quota.many_pairs
#print axioms Erdos332.Quota.block_price
#print axioms Erdos332.Quota.grid_half
#print axioms Erdos332.Quota.full_majority
#print axioms Erdos332.Quota.complete_width
#print axioms Erdos332.Quota.erdos_332
#print axioms Erdos332.Quota.exhaustive
#print axioms Erdos332.Quota.one_edge
#print axioms Erdos332.Quota.graph_forces
#print axioms Erdos332.Quota.colors_force
#print axioms Erdos332.Quota.make_pairs
#print axioms Erdos332.Quota.graph_sequence
#print axioms Erdos332.Quota.make_emitter
#print axioms Erdos332.Quota.hits_succ
#print axioms Erdos332.Quota.even_in
#print axioms Erdos332.Quota.first_odd
#print axioms Erdos332.Quota.second_odd
#print axioms Erdos332.Quota.retained
#print axioms Erdos332.Quota.readings
#print axioms Erdos332.Quota.keep_label
#print axioms Erdos332.Quota.isolated
#print axioms Erdos332.Quota.trace_avoids
#print axioms Erdos332.Quota.trace_has
#print axioms Erdos332.Quota.graph_range
#print axioms Erdos332.Quota.graph_criterion
#print axioms Erdos332.Quota.graph_width
#print axioms Erdos332.Quota.label_pos
#print axioms Erdos332.Quota.fence_strict
#print axioms Erdos332.Quota.segment
#print axioms Erdos332.Quota.index_interval
#print axioms Erdos332.Quota.at_fence
#print axioms Erdos332.Quota.inside_run
#print axioms Erdos332.Quota.changes
#print axioms Erdos332.Quota.color_thin
#print axioms Erdos332.Quota.full_run
#print axioms Erdos332.Quota.palette_available
#print axioms Erdos332.Quota.palette_controls
#print axioms Erdos332.Quota.interval_width
#print axioms Erdos332.Quota.palette_range
#print axioms Erdos332.Quota.palette_example
#print axioms Erdos332.Quota.half_failure
#print axioms Erdos332.Quota.unbounded_index
#print axioms Erdos332.Quota.code_iff
#print axioms Erdos332.Quota.reduction
#print axioms Erdos332.Quota.exact_zero
#print axioms Erdos332.Quota.mobile_of_fixed
#print axioms Erdos332.Quota.capacity_on_moves
#print axioms Erdos332.Quota.to_width
#print axioms Erdos332.Quota.promoted
#print axioms Erdos332.Quota.moving_sufficient
#print axioms Erdos332.Quota.moving_classification
#print axioms Erdos332.Quota.mobile_of_majority
#print axioms Erdos332.Quota.majority_transfer
#print axioms Erdos332.Quota.flexible_rule
#print axioms Erdos332.Quota.one_sampler
#print axioms Erdos332.Quota.flexible_reduction
#print axioms Erdos332.Quota.all_inputs
#print axioms Erdos332.Quota.exact_remainder
#print axioms Erdos332.Quota.fixed_is_move
#print axioms Erdos332.Quota.goal_needed
#print axioms Erdos332.Quota.goal_applies
#print axioms Erdos332.Quota.all_moves
#print axioms Erdos332.Quota.all_fixed
#print axioms Erdos332.Quota.repeat_list
#print axioms Erdos332.Quota.repeat_forces
#print axioms Erdos332.Quota.preserving
#print axioms Erdos332.Quota.universal
#print axioms Erdos332.Quota.single_profile
#print axioms Erdos332.Quota.all_profiles
#print axioms Erdos332.Quota.one_width
#print axioms Erdos332.Quota.sharp_half
#print axioms Erdos332.Quota.cover_at_width
#print axioms Erdos332.Quota.main_question
#print axioms Erdos332.Quota.full_cover
#print axioms Erdos332.Quota.graph_test
#print axioms Erdos332.Quota.uniform_test
#print axioms Erdos332.Quota.attainable
#print axioms Erdos332.Quota.exact_threshold
#print axioms Erdos332.Quota.no_uniform_width
#print axioms Erdos332.Quota.clique_obstruction
#print axioms Erdos332.Quota.variable_positions
#print axioms Erdos332.Quota.mobile_graph
#print axioms Erdos332.Quota.one_absolute_rule
#print axioms Erdos332.Quota.robust_clique
#print axioms Erdos332.Quota.complete_movable
#print axioms Erdos332.Quota.arbitrary_objective
#print axioms Erdos332.Quota.single_preservation
#print axioms Erdos332.Quota.all_goals
