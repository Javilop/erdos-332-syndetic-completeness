import EraseDensity

/-! Entry points. All strict lower fractions are rational comparisons with an explicit positive margin. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

theorem classification_on_lists (A : Set ℕ) (p q : ℕ) (hq : 0 < q) :
    attainable A p q ↔ ∀ k : ℕ, k*p < q → rankAtLeast A (k+1) :=
  exact_threshold A p hq

theorem at_reciprocal (A : Set ℕ) (k : ℕ) (hk : 0 < k) :
    attainable A 1 k ↔ rankAtLeast A k :=
  at_one_over A hk

theorem positive_fraction (A : Set ℕ) :
    attainable A 0 1 ↔ ∀ k, rankAtLeast A (k+1) :=
  at_zero A

theorem one_witness (A : Set ℕ) (ha : cofinal A) (g : ℕ → ℕ) :
    StrictMono (sample g A) ∧ Set.range (sample g A) ⊆ A ∧
    (∀ i, g i ≤ sample g A i) ∧ zeroBanach (Set.range (sample g A)) ∧
    (∀ i, ∃ N, ∀ n ≥ N, sample g (initial A n) i = sample g A i) ∧
    (∀ p q, 0 < q → (sound (sample g A) p q ↔ attainable A p q)) :=
  ⟨sample_mono ha g,sample_inside ha g,sample_floor ha g,sample_sparse ha g,
    sample_limit ha g,fun p _ hq => simultaneous ha g p hq⟩

theorem allowed_shifts (A : Set ℕ) (ha : cofinal A) (g : ℕ → ℕ) (p q : ℕ) (hq : 0 < q) :
    (∀ X, movingAbove (sample g A) p q X → HasBoundedGaps (D_A X)) ↔ threshold A p q :=
  mobile_optimal ha g p hq

theorem adversary (A T : Set ℕ) (k p q : ℕ) (hk : 0 < k) (hp : k*p < q)
    (ht : thick T) (hn : ¬rich A T (k+1)) (e : ℕ → ℕ) (he : StrictMono e) (ha : Set.range e ⊆ A) :
    ∃ B, B ⊆ Set.range e ∧ above e p q B ∧ ¬HasBoundedGaps (D_A B) :=
  bad_input he ha ht hn hk hp

theorem width_threshold (A : Set ℕ) (p q m : ℕ) (hp : p < q) (hm : 0 < m) :
    commonWidth A p q m ↔ q ≤ 2*p ∧ exactWidth A m :=
  common_exact A hp hm

theorem majority_width (A B : Set ℕ) (ha : cofinal A) (g : ℕ → ℕ) (m : ℕ)
    (hm : 0 < m) (hw : exactWidth A m) (hh : above (sample g A) 1 2 B) :
    exactWidth B m :=
  preserve_width ha g hm hw hh

theorem same_d (k : ℕ) (hk : 2 ≤ k) :
    zeroBanach (model k) ∧ D_A (model k) = Set.univ ∧
    ∀ p q, 0 < q → (attainable (model k) p q ↔ q ≤ k*p) :=
  ⟨model_sparse k,model_full (Or.inl hk),fun _ _ hq => model_exact (by omega) hq⟩

theorem threshold_zero :
    zeroBanach (model 0) ∧ D_A (model 0) = Set.univ ∧ attainable (model 0) 0 1 :=
  ⟨model_sparse _,model_full (Or.inr rfl),model_zero⟩

theorem threshold_one (p q : ℕ) (hq : 0 < q) :
    attainable (model 1) p q ↔ q ≤ 1*p :=
  model_exact (k := 1) (by decide) hq

theorem erdos_test (A : Set ℕ) :
    erdos_332.answer A ↔ HasBoundedGaps (D_A A) :=
  exact_answer A

theorem one_fixed_test (g : ℕ → ℕ) :
    StrictMono (fixedList g) ∧ (∀ i, g i ≤ fixedList g i) ∧
    (∀ X, ¬zeroBanach X → movingAbove (fixedList g) 0 1 X) ∧
    (∃ X, zeroBanach X ∧ movingAbove (fixedList g) 0 1 X) ∧
    (∀ X, movingAbove (fixedList g) 0 1 X → HasBoundedGaps (D_A X)) :=
  fixed_rule g

end Erdos332.Quota.Erase

#print axioms Erdos332.Quota.Erase.Band.lp
#print axioms Erdos332.Quota.Erase.Band.wl
#print axioms Erdos332.Quota.Erase.Band.dl
#print axioms Erdos332.Quota.Erase.Band.wh
#print axioms Erdos332.Quota.Erase.Band.make
#print axioms Erdos332.Quota.Erase.Band.low
#print axioms Erdos332.Quota.Erase.Band.high
#print axioms Erdos332.Quota.Erase.Band.kept
#print axioms Erdos332.Quota.Erase.Band.scale
#print axioms Erdos332.Quota.Erase.Band.one_cut
#print axioms Erdos332.Quota.Erase.Band.close_cell
#print axioms Erdos332.Quota.Erase.Band.near_cell
#print axioms Erdos332.Quota.Erase.Band.cross
#print axioms Erdos332.Quota.Erase.swap_counts
#print axioms Erdos332.Quota.Erase.cheap_cut
#print axioms Erdos332.Quota.Erase.heavy_class
#print axioms Erdos332.Quota.Erase.restrict_clique
#print axioms Erdos332.Quota.Erase.tail_cap
#print axioms Erdos332.Quota.Erase.max_clique
#print axioms Erdos332.Quota.Erase.joined
#print axioms Erdos332.Quota.Erase.empty_control
#print axioms Erdos332.Quota.Erase.paint_lt
#print axioms Erdos332.Quota.Erase.paint_inj
#print axioms Erdos332.Quota.Erase.paint_flip
#print axioms Erdos332.Quota.Erase.extend
#print axioms Erdos332.Quota.Erase.tower_exists
#print axioms Erdos332.Quota.Erase.limits
#print axioms Erdos332.Quota.Erase.stage_bound
#print axioms Erdos332.Quota.Erase.thin_positive
#print axioms Erdos332.Quota.Erase.thin_thick
#print axioms Erdos332.Quota.Erase.thin_subset
#print axioms Erdos332.Quota.Erase.captured
#print axioms Erdos332.Quota.Erase.charge
#print axioms Erdos332.Quota.Erase.telescope
#print axioms Erdos332.Quota.Erase.trim
#print axioms Erdos332.Quota.Erase.keep
#print axioms Erdos332.Quota.Erase.pullback
#print axioms Erdos332.Quota.Erase.budget
#print axioms Erdos332.Quota.Erase.slack
#print axioms Erdos332.Quota.Erase.fit_below
#print axioms Erdos332.Quota.Erase.round_down
#print axioms Erdos332.Quota.Erase.bad_input
#print axioms Erdos332.Quota.Erase.necessary
#print axioms Erdos332.Quota.Erase.distinct_bins
#print axioms Erdos332.Quota.Erase.packed
#print axioms Erdos332.Quota.Erase.apart_disjoint
#print axioms Erdos332.Quota.Erase.local_union
#print axioms Erdos332.Quota.Erase.press_clique
#print axioms Erdos332.Quota.Erase.press_union
#print axioms Erdos332.Quota.Erase.admissible_local
#print axioms Erdos332.Quota.Erase.one_site
#print axioms Erdos332.Quota.Erase.repeated
#print axioms Erdos332.Quota.Erase.fallback
#print axioms Erdos332.Quota.Erase.far_thick
#print axioms Erdos332.Quota.Erase.extract
#print axioms Erdos332.Quota.Erase.packed_id
#print axioms Erdos332.Quota.Erase.can_unpack
#print axioms Erdos332.Quota.Erase.pick_spec
#print axioms Erdos332.Quota.Erase.best_spec
#print axioms Erdos332.Quota.Erase.pick_same
#print axioms Erdos332.Quota.Erase.best_same
#print axioms Erdos332.Quota.Erase.best_limit
#print axioms Erdos332.Quota.Erase.length_pos
#print axioms Erdos332.Quota.Erase.prior_succ
#print axioms Erdos332.Quota.Erase.prior_strict
#print axioms Erdos332.Quota.Erase.later
#print axioms Erdos332.Quota.Erase.clock_bounds
#print axioms Erdos332.Quota.Erase.clock_eq
#print axioms Erdos332.Quota.Erase.batch_spec
#print axioms Erdos332.Quota.Erase.batch_press
#print axioms Erdos332.Quota.Erase.batch_limit
#print axioms Erdos332.Quota.Erase.gate_limit
#print axioms Erdos332.Quota.Erase.sample_limit
#print axioms Erdos332.Quota.Erase.block_spec
#print axioms Erdos332.Quota.Erase.gate_mono
#print axioms Erdos332.Quota.Erase.separated
#print axioms Erdos332.Quota.Erase.lookup_mem
#print axioms Erdos332.Quota.Erase.lookup_lt
#print axioms Erdos332.Quota.Erase.index_bound
#print axioms Erdos332.Quota.Erase.inside_block
#print axioms Erdos332.Quota.Erase.sample_inside
#print axioms Erdos332.Quota.Erase.sample_mono
#print axioms Erdos332.Quota.Erase.sample_floor
#print axioms Erdos332.Quota.Erase.beyond_gate
#print axioms Erdos332.Quota.Erase.same_block
#print axioms Erdos332.Quota.Erase.sample_squares
#print axioms Erdos332.Quota.Erase.square_count
#print axioms Erdos332.Quota.Erase.zero_of_squares
#print axioms Erdos332.Quota.Erase.sample_sparse
#print axioms Erdos332.Quota.Erase.finite_block
#print axioms Erdos332.Quota.Erase.squeeze
#print axioms Erdos332.Quota.Erase.force_rank
#print axioms Erdos332.Quota.Erase.choose_rank
#print axioms Erdos332.Quota.Erase.universal
#print axioms Erdos332.Quota.Erase.smaller_rank
#print axioms Erdos332.Quota.Erase.has_sites
#print axioms Erdos332.Quota.Erase.threshold_sites
#print axioms Erdos332.Quota.Erase.exact_threshold
#print axioms Erdos332.Quota.Erase.simultaneous
#print axioms Erdos332.Quota.Erase.at_one_over
#print axioms Erdos332.Quota.Erase.at_zero
#print axioms Erdos332.Quota.Erase.rank_two
#print axioms Erdos332.Quota.Erase.full_rate
#print axioms Erdos332.Quota.Erase.gap_iff
#print axioms Erdos332.Quota.Erase.translate_card
#print axioms Erdos332.Quota.Erase.translate_clique
#print axioms Erdos332.Quota.Erase.anchor_mono
#print axioms Erdos332.Quota.Erase.in_cluster
#print axioms Erdos332.Quota.Erase.cluster_apart
#print axioms Erdos332.Quota.Erase.cluster_late
#print axioms Erdos332.Quota.Erase.piece_valid
#print axioms Erdos332.Quota.Erase.cluster_valid
#print axioms Erdos332.Quota.Erase.copies
#print axioms Erdos332.Quota.Erase.short_cluster
#print axioms Erdos332.Quota.Erase.isolate
#print axioms Erdos332.Quota.Erase.model_sparse
#print axioms Erdos332.Quota.Erase.model_upper
#print axioms Erdos332.Quota.Erase.shape_in
#print axioms Erdos332.Quota.Erase.model_lower
#print axioms Erdos332.Quota.Erase.model_positive
#print axioms Erdos332.Quota.Erase.model_full
#print axioms Erdos332.Quota.Erase.model_exact
#print axioms Erdos332.Quota.Erase.model_zero
#print axioms Erdos332.Quota.Erase.single_band
#print axioms Erdos332.Quota.Erase.window_fits
#print axioms Erdos332.Quota.Erase.no_common
#print axioms Erdos332.Quota.Erase.pairs
#print axioms Erdos332.Quota.Erase.preserves
#print axioms Erdos332.Quota.Erase.full_above
#print axioms Erdos332.Quota.Erase.halve
#print axioms Erdos332.Quota.Erase.preserve_width
#print axioms Erdos332.Quota.Erase.common_exact
#print axioms Erdos332.Quota.Erase.movable_above
#print axioms Erdos332.Quota.Erase.mobile_exact
#print axioms Erdos332.Quota.Erase.mobile_optimal
#print axioms Erdos332.Quota.Erase.erdos_332
#print axioms Erdos332.Quota.Erase.exact_answer
#print axioms Erdos332.Quota.Erase.shift_count
#print axioms Erdos332.Quota.Erase.shift_hits
#print axioms Erdos332.Quota.Erase.classical_case
#print axioms Erdos332.Quota.Erase.fixed_rule
#print axioms Erdos332.Quota.Erase.classification_on_lists
#print axioms Erdos332.Quota.Erase.at_reciprocal
#print axioms Erdos332.Quota.Erase.positive_fraction
#print axioms Erdos332.Quota.Erase.one_witness
#print axioms Erdos332.Quota.Erase.allowed_shifts
#print axioms Erdos332.Quota.Erase.adversary
#print axioms Erdos332.Quota.Erase.width_threshold
#print axioms Erdos332.Quota.Erase.majority_width
#print axioms Erdos332.Quota.Erase.same_d
#print axioms Erdos332.Quota.Erase.threshold_zero
#print axioms Erdos332.Quota.Erase.threshold_one
#print axioms Erdos332.Quota.Erase.erdos_test
#print axioms Erdos332.Quota.Erase.one_fixed_test
