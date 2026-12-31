import SelectBarrier

/-! Public statements for the convergent selection theorem. For the finite
code and the fallback convention, see SelectScan, SelectSlot and SelectStream. -/
namespace Erdos332.Quota.Select
set_option autoImplicit false

theorem finite_input (g : ℕ → ℕ) {a c : ℕ → Bool} (n : ℕ) (h : ∀ i < n, a i = c i) :
    pass g a n = pass g c n :=
  pass_local g h

theorem stable_output (g : ℕ → ℕ) {a : ℕ → Bool} {A : Set ℕ} (h : reads a A) (i : ℕ) :
    ∃ k, ∀ n ≥ k, pass g a n i = sample g A i :=
  settles g h i

theorem revision_example :
    let a : ℕ → Bool := fun i => decide (i = 0 ∨ i = 2 ∨ i = 3)
    pass (fun _ => 0) a 3 0 = 0 ∧ pass (fun _ => 0) a 4 0 = 2 := by decide

theorem thin_subsequence (g : ℕ → ℕ) {A : Set ℕ} (h : A.Infinite) :
    StrictMono (sample g A) ∧ Set.range (sample g A) ⊆ A ∧
    (∀ i, g i ≤ sample g A i) ∧
    (∀ j, sample g A (2*j+1) + (j+1) ≤ sample g A (2*(j+1))) :=
  ⟨sample_mono g A,sample_mem g h,above g A,separation g A⟩

theorem majority_preserves (g : ℕ → ℕ) (A B : Set ℕ)
    (h : majority (sample g A) B) : D_A A ⊆ D_A B :=
  preserved_fixed h

theorem moving_preserves (g : ℕ → ℕ) (A B : Set ℕ) {p : ℕ} (hp : 0 < p)
    (h : moved (sample g A) (quota p) B) : D_A A ⊆ D_A B :=
  preserved hp h

theorem tolerance (g : ℕ → ℕ) {A B : Set ℕ} {m b p : ℕ} (hp : 0 < p)
    (h : exactWidth A m) (hs : moved (sample g A) (quota p) (near B b)) :
    exactWidth B (m+2*b) :=
  shifted_width h hp hs

theorem every_width (g : ℕ → ℕ) {A : Set ℕ} (ha : A.Infinite) {m : ℕ} (hm : 0 < m) :
    halfTest (sample g A) m ↔ ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+(m : ℤ) :=
  exact_half g ha hm

theorem fixed_rule (g : ℕ → ℕ) {A : Set ℕ} (ha : A.Infinite) {p : ℕ} (hp : 0 < p) :
    passes (sample g A) (quota p) ↔ HasBoundedGaps (D_A A) :=
  exact_rule g ha hp

theorem arbitrary_goals {ι : Type*} (G : ι → ℕ → ℕ) (A : ι → Set ℕ)
    (hA : ∀ i, (A i).Infinite) (P : ι → ℕ) (hP : ∀ i, 0 < P i)
    (Q : (ι → Set ℕ) → Prop) (hQ : Monotone Q) :
    goalTest (fun i => sample (G i) (A i)) (fun i => quota (P i)) Q ↔
      Q (fun i => recurrent (A i)) :=
  exact_for_goals G A hA P hP Q hQ

theorem proposed_answer (A : Set ℕ) :
    Erdos332.Quota.Select.erdos_332.answer A ↔ HasBoundedGaps (D_A A) :=
  uniform_answer A

theorem sharp_counter (E : Menu) (h : localOnGood E) (he : ordered E) :
    ∃ A B : Set ℕ, B ⊆ A ∧ D_A A = Set.univ ∧ D_A B = {0} ∧
      Good A ∧ ¬Good B ∧ (∀ i, negligible (E i A) (A \ B)) ∧ indistinguishable E A B :=
  counter_input E h he

theorem sharp_selection (g : ℕ → ℕ) :
    (ordered (selectorMenu g) ∧ covers (selectorMenu g)) ∧
    (∀ E : Menu, ordered E → localOnGood E → ¬covers E) :=
  ⟨⟨fun _ A _ => sample_mono g A,one_limit g⟩,fun E he h => no_continuous E h he⟩

end Erdos332.Quota.Select

#print axioms Erdos332.Quota.Select.scan_spec
#print axioms Erdos332.Quota.Select.scan_local
#print axioms Erdos332.Quota.Select.first_none
#print axioms Erdos332.Quota.Select.first_some
#print axioms Erdos332.Quota.Select.eventually_first
#print axioms Erdos332.Quota.Select.site_local
#print axioms Erdos332.Quota.Select.probe_local
#print axioms Erdos332.Quota.Select.site_limit
#print axioms Erdos332.Quota.Select.probe_limit
#print axioms Erdos332.Quota.Select.next_bound
#print axioms Erdos332.Quota.Select.next_mem
#print axioms Erdos332.Quota.Select.slot_order
#print axioms Erdos332.Quota.Select.slot_mem
#print axioms Erdos332.Quota.Select.slot_gap
#print axioms Erdos332.Quota.Select.target_eq
#print axioms Erdos332.Quota.Select.pass_local
#print axioms Erdos332.Quota.Select.pairs_limit
#print axioms Erdos332.Quota.Select.settles
#print axioms Erdos332.Quota.Select.weave_eq
#print axioms Erdos332.Quota.Select.positions
#print axioms Erdos332.Quota.Select.stage
#print axioms Erdos332.Quota.Select.sample_order
#print axioms Erdos332.Quota.Select.separation
#print axioms Erdos332.Quota.Select.sample_mono
#print axioms Erdos332.Quota.Select.above
#print axioms Erdos332.Quota.Select.sample_mem
#print axioms Erdos332.Quota.Select.pattern
#print axioms Erdos332.Quota.Select.excludes
#print axioms Erdos332.Quota.Select.pos_preserved
#print axioms Erdos332.Quota.Select.has_zero
#print axioms Erdos332.Quota.Select.preserved
#print axioms Erdos332.Quota.Select.preserved_fixed
#print axioms Erdos332.Quota.Select.shifted_width
#print axioms Erdos332.Quota.Select.infinite_of_gap
#print axioms Erdos332.Quota.Select.quota_on_sample
#print axioms Erdos332.Quota.Select.exact_at
#print axioms Erdos332.Quota.Select.exact_half
#print axioms Erdos332.Quota.Select.exact_rule
#print axioms Erdos332.Quota.Select.exact_for_goals
#print axioms Erdos332.Quota.Select.erdos_332
#print axioms Erdos332.Quota.Select.uniform_answer
#print axioms Erdos332.Quota.Select.ap_good
#print axioms Erdos332.Quota.Select.ap_spaced
#print axioms Erdos332.Quota.Select.freeze
#print axioms Erdos332.Quota.Select.cut_large
#print axioms Erdos332.Quota.Select.cut_frozen
#print axioms Erdos332.Quota.Select.ladder
#print axioms Erdos332.Quota.Select.where_core
#print axioms Erdos332.Quota.Select.agrees_step
#print axioms Erdos332.Quota.Select.spaced_step
#print axioms Erdos332.Quota.Select.spaced_new
#print axioms Erdos332.Quota.Select.locks
#print axioms Erdos332.Quota.Select.marks_before
#print axioms Erdos332.Quota.Select.prefix_agreement
#print axioms Erdos332.Quota.Select.spacing
#print axioms Erdos332.Quota.Select.lock_growth
#print axioms Erdos332.Quota.Select.pale_agrees
#print axioms Erdos332.Quota.Select.pale_cut
#print axioms Erdos332.Quota.Select.at_mark
#print axioms Erdos332.Quota.Select.red_mono
#print axioms Erdos332.Quota.Select.left_kept
#print axioms Erdos332.Quota.Select.full_agrees
#print axioms Erdos332.Quota.Select.left_high
#print axioms Erdos332.Quota.Select.pale_d
#print axioms Erdos332.Quota.Select.full_d
#print axioms Erdos332.Quota.Select.full_good
#print axioms Erdos332.Quota.Select.pale_bad
#print axioms Erdos332.Quota.Select.red_spacing
#print axioms Erdos332.Quota.Select.later_unique
#print axioms Erdos332.Quota.Select.marked_bound
#print axioms Erdos332.Quota.Select.reading_union
#print axioms Erdos332.Quota.Select.invisible
#print axioms Erdos332.Quota.Select.row_transfer
#print axioms Erdos332.Quota.Select.row_fixed
#print axioms Erdos332.Quota.Select.counter_input
#print axioms Erdos332.Quota.Select.no_continuous
#print axioms Erdos332.Quota.Select.one_limit
#print axioms Erdos332.Quota.Select.discontinuous
#print axioms Erdos332.Quota.Select.finite_input
#print axioms Erdos332.Quota.Select.stable_output
#print axioms Erdos332.Quota.Select.revision_example
#print axioms Erdos332.Quota.Select.thin_subsequence
#print axioms Erdos332.Quota.Select.majority_preserves
#print axioms Erdos332.Quota.Select.moving_preserves
#print axioms Erdos332.Quota.Select.tolerance
#print axioms Erdos332.Quota.Select.every_width
#print axioms Erdos332.Quota.Select.fixed_rule
#print axioms Erdos332.Quota.Select.arbitrary_goals
#print axioms Erdos332.Quota.Select.proposed_answer
#print axioms Erdos332.Quota.Select.sharp_counter
#print axioms Erdos332.Quota.Select.sharp_selection
