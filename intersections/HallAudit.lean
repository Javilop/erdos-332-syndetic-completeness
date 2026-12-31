import HallBoundary

/-! Reader-facing statements. Thresholds are strict. The numerator and denominator are natural numbers. -/
namespace Erdos332.Quota.Hall
open Finset Erase
open scoped Classical
set_option autoImplicit false

theorem fixed_rule (g : ℕ → ℕ) :
    StrictMono (master g) ∧ (∀ i, g i ≤ master g i) ∧ zeroBanach (Set.range (master g)) ∧
    (∀ X, ¬zeroBanach X → movingAbove (master g) 0 1 X) ∧
    movingAbove (master g) 0 1 (Set.range (master g)) :=
  master_properties g

theorem finite_family {ι : Type*} [Fintype ι] [Nonempty ι] (g : ℕ → ℕ) (X : ι → Set ℕ)
    (h : ∀ i, movingAbove (master g) 0 1 (X i)) :
    HasBoundedGaps {d : ℤ | ∀ i, d ∈ D_A (X i)} :=
  finite_inputs g X h

theorem catalogue (X : Set ℕ) : erdos_332.answer X → HasBoundedGaps (D_A X) :=
  erdos_332 X

theorem simultaneous_choice (R : Set ℕ) (hr : cofinal R) (g : ℕ → ℕ) :
    StrictMono (sample g R) ∧ Set.range (sample g R) ⊆ R ∧
    (∀ j, g j ≤ sample g R j) ∧
    (∀ j, ∃ N, ∀ n ≥ N, sample g (initial R n) j = sample g R j) ∧
    (∀ U, positive U → ∀ p q, 0 < q →
      (atMost R U p q ↔ ∀ X, shifted (sample g R) p q X → ¬avoids X U)) :=
  ⟨sample_mono hr g,sample_inside hr g,sample_floor hr g,sample_limit hr g,
    fun _ hu _ _ hq => one_mask hr g hu hq⟩

theorem counterexample (R U : Set ℕ) (p q : ℕ) (hq : 0 < q) (hu : positive U)
    (hn : ¬atMost R U p q) (e : ℕ → ℕ) (he : valid e R) :
    ∃ B, B ⊆ Set.range e ∧ above e p q B ∧ avoids B U :=
  witness he.1 he.2 hu hq hn

theorem one_reference (R : Set ℕ) (hr : cofinal R) (p q : ℕ) (hq : 0 < q) :
    (∀ T, positive T → thick T → atMost R T p q) ↔
      ∀ k : ℕ, k*p < q → rankAtLeast R (k+1) :=
  collapse hr hq

theorem prescribed (R S : Set ℕ) (hr : cofinal R) (p q : ℕ) (hq : 0 < q) :
    (∀ T, positive T → thick T → atMost R (T ∩ S) p q) ↔
      ∃ e, valid e R ∧ ∀ X, above e p q X → success S X :=
  exact_mask hr hq

theorem all_objectives {ι : Type*} (R : ι → Set ℕ) (hr : ∀ i, cofinal (R i))
    (p q : ι → ℕ) (hq : ∀ i, 0 < q i) (Q : (ι → Set ℕ) → Prop) (hQ : Monotone Q) :
    possible R p q Q ↔ criterion R p q Q :=
  classification hr hq hQ

theorem intersections {ι : Type*} (R : ι → Set ℕ) (hr : ∀ i, cofinal (R i))
    (p q : ι → ℕ) (hq : ∀ i, 0 < q i) :
    (∃ E : ι → ℕ → ℕ, (∀ i, valid (E i) (R i)) ∧
      ∀ X : ι → Set ℕ, (∀ i, above (E i) (p i) (q i) (X i)) → jointly X) ↔
    ¬∃ U : ι → Set ℕ, thick {d | ∃ i, d ∈ U i} ∧
      ∀ i, positive (U i) ∧ ¬atMost (R i) (U i) (p i) (q i) :=
  joint_iff hr hq

theorem common_width {ι : Type*} (R : ι → Set ℕ) (hr : ∀ i, cofinal (R i))
    (p q : ι → ℕ) (hp : ∀ i, p i < q i) (m : ℕ) (hm : 0 < m) :
    uniform R p q m ↔ (∀ i, q i ≤ 2*p i) ∧ width R m :=
  uniform_iff hr hp hm

theorem optimal_rank {ι : Type*} [Fintype ι] (k : ℕ) (hk : 2 ≤ k)
    (p q : ι → ℕ) (hq : ∀ i, 0 < q i) :
    barrier k p q ↔ ∀ A, rankAtLeast A k →
      ∃ E : ι → ℕ → ℕ, (∀ i, valid (E i) A) ∧ ∀ X : ι → Set ℕ,
        (∀ i, above (E i) (p i) (q i) (X i)) → jointly X :=
  finite_boundary hk hq

theorem sharp_failure {ι : Type*} (k : ℕ) (hk : 2 ≤ k) (p q : ι → ℕ)
    (hq : ∀ i, 0 < q i) (hn : ¬barrier k p q) :
    ∃ A : Set ℕ, zeroBanach A ∧ D_A A = Set.univ ∧ rankAtLeast A k ∧
      ¬rankAtLeast A (k+1) ∧ defeated A p q :=
  defeat hk hq hn

theorem six_and_five :
    barrier 6 (fun _ : Bool => 1) (fun _ => 3) ∧
    ¬barrier 5 (fun _ : Bool => 1) (fun _ => 3) :=
  six_sharp 1 3 (by decide) (by decide)

theorem five_and_four :
    barrier 5 (fun _ : Bool => 2) (fun _ => 5) ∧
    ¬barrier 4 (fun _ : Bool => 2) (fun _ => 5) :=
  five_sharp 2 5 (by decide) (by decide)

theorem all_positive {ι : Type*} [Fintype ι] [Nonempty ι] (R : Set ℕ) (hr : cofinal R)
    (g : ℕ → ℕ) :
    attainable R 0 1 ↔ ∀ B : ι → Set ℕ,
      (∀ i, movingAbove (sample g R) 0 1 (B i)) → jointly B :=
  positive_iff hr g

end Erdos332.Quota.Hall

#print axioms Erdos332.Quota.Hall.extract_cap
#print axioms Erdos332.Quota.Hall.cap_union
#print axioms Erdos332.Quota.Hall.repeat_cap
#print axioms Erdos332.Quota.Hall.schedule
#print axioms Erdos332.Quota.Hall.batch_spec
#print axioms Erdos332.Quota.Hall.batch_cap
#print axioms Erdos332.Quota.Hall.batch_limit
#print axioms Erdos332.Quota.Hall.gate_limit
#print axioms Erdos332.Quota.Hall.sample_limit
#print axioms Erdos332.Quota.Hall.block_spec
#print axioms Erdos332.Quota.Hall.gate_mono
#print axioms Erdos332.Quota.Hall.separated
#print axioms Erdos332.Quota.Hall.index_bound
#print axioms Erdos332.Quota.Hall.inside_block
#print axioms Erdos332.Quota.Hall.sample_inside
#print axioms Erdos332.Quota.Hall.sample_mono
#print axioms Erdos332.Quota.Hall.sample_floor
#print axioms Erdos332.Quota.Hall.shift_zero
#print axioms Erdos332.Quota.Hall.finite_block
#print axioms Erdos332.Quota.Hall.squeeze
#print axioms Erdos332.Quota.Hall.force
#print axioms Erdos332.Quota.Hall.diameter_card
#print axioms Erdos332.Quota.Hall.uniform_tail
#print axioms Erdos332.Quota.Hall.cells
#print axioms Erdos332.Quota.Hall.clear_tail
#print axioms Erdos332.Quota.Hall.clear_pull
#print axioms Erdos332.Quota.Hall.fit
#print axioms Erdos332.Quota.Hall.witness
#print axioms Erdos332.Quota.Hall.one_mask
#print axioms Erdos332.Quota.Hall.best_mask
#print axioms Erdos332.Quota.Hall.needed
#print axioms Erdos332.Quota.Hall.enough
#print axioms Erdos332.Quota.Hall.classification
#print axioms Erdos332.Quota.Hall.universal
#print axioms Erdos332.Quota.Hall.signed
#print axioms Erdos332.Quota.Hall.gaps
#print axioms Erdos332.Quota.Hall.mono_gap
#print axioms Erdos332.Quota.Hall.obstruction_iff
#print axioms Erdos332.Quota.Hall.joint_iff
#print axioms Erdos332.Quota.Hall.same_lists
#print axioms Erdos332.Quota.Hall.protect
#print axioms Erdos332.Quota.Hall.keep_width
#print axioms Erdos332.Quota.Hall.uniform_iff
#print axioms Erdos332.Quota.Hall.guaranteed
#print axioms Erdos332.Quota.Hall.exact_mask
#print axioms Erdos332.Quota.Hall.no_mask
#print axioms Erdos332.Quota.Hall.collapse
#print axioms Erdos332.Quota.Hall.unmasked
#print axioms Erdos332.Quota.Hall.with_tolerance
#print axioms Erdos332.Quota.Hall.tail_light
#print axioms Erdos332.Quota.Hall.rank_forces
#print axioms Erdos332.Quota.Hall.universal_rank
#print axioms Erdos332.Quota.Hall.light_sub
#print axioms Erdos332.Quota.Hall.no_small
#print axioms Erdos332.Quota.Hall.some_edge
#print axioms Erdos332.Quota.Hall.redirected
#print axioms Erdos332.Quota.Hall.under
#print axioms Erdos332.Quota.Hall.lift_transfers
#print axioms Erdos332.Quota.Hall.lift_into
#print axioms Erdos332.Quota.Hall.light_image
#print axioms Erdos332.Quota.Hall.filtered_sub
#print axioms Erdos332.Quota.Hall.filtered_sparse
#print axioms Erdos332.Quota.Hall.filtered_copies
#print axioms Erdos332.Quota.Hall.filtered_low
#print axioms Erdos332.Quota.Hall.filtered_rank
#print axioms Erdos332.Quota.Hall.twin
#print axioms Erdos332.Quota.Hall.all_differences
#print axioms Erdos332.Quota.Hall.defeat
#print axioms Erdos332.Quota.Hall.third_clique
#print axioms Erdos332.Quota.Hall.swap
#print axioms Erdos332.Quota.Hall.one_color
#print axioms Erdos332.Quota.Hall.six
#print axioms Erdos332.Quota.Hall.five
#print axioms Erdos332.Quota.Hall.triple
#print axioms Erdos332.Quota.Hall.two_free
#print axioms Erdos332.Quota.Hall.cycle_light
#print axioms Erdos332.Quota.Hall.below_cycle
#print axioms Erdos332.Quota.Hall.six_sharp
#print axioms Erdos332.Quota.Hall.five_sharp
#print axioms Erdos332.Quota.Hall.restrict_ind
#print axioms Erdos332.Quota.Hall.positive_product
#print axioms Erdos332.Quota.Hall.thin_many
#print axioms Erdos332.Quota.Hall.product
#print axioms Erdos332.Quota.Hall.correct_shift
#print axioms Erdos332.Quota.Hall.positive_rate
#print axioms Erdos332.Quota.Hall.positive_joint
#print axioms Erdos332.Quota.Hall.positive_iff
#print axioms Erdos332.Quota.Hall.finite_boundary
#print axioms Erdos332.Quota.Hall.master_properties
#print axioms Erdos332.Quota.Hall.finite_inputs
#print axioms Erdos332.Quota.Hall.erdos_332
#print axioms Erdos332.Quota.Hall.fixed_rule
#print axioms Erdos332.Quota.Hall.finite_family
#print axioms Erdos332.Quota.Hall.catalogue
#print axioms Erdos332.Quota.Hall.simultaneous_choice
#print axioms Erdos332.Quota.Hall.counterexample
#print axioms Erdos332.Quota.Hall.one_reference
#print axioms Erdos332.Quota.Hall.prescribed
#print axioms Erdos332.Quota.Hall.all_objectives
#print axioms Erdos332.Quota.Hall.intersections
#print axioms Erdos332.Quota.Hall.common_width
#print axioms Erdos332.Quota.Hall.optimal_rank
#print axioms Erdos332.Quota.Hall.sharp_failure
#print axioms Erdos332.Quota.Hall.six_and_five
#print axioms Erdos332.Quota.Hall.five_and_four
#print axioms Erdos332.Quota.Hall.all_positive
