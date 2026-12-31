import LawResources

/-! Public statements. The finite code is in LawSite, LawForm and LawSwitch.
The candidate condition uses only the input bits. Its certification theorem
works with arbitrary feedback, not just feedback supplied by the input. -/
namespace Erdos332.Quota.Law
open scoped Classical
set_option autoImplicit false

theorem main (A : Set ℕ) :
    (∃ p : ℕ, 0 < p ∧ ∀ K, ∃ n ≥ K, ∀ s ∈ board (tape A) n,
       (p+1)*s.length ≤ 2*p*count (tape A) s) ↔ HasBoundedGaps (D_A A) := by
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨p,hp,(exact_operating_point (tape_reads _) hp).mp h⟩
  rintro ⟨p,hp,h⟩
  exact ⟨p,hp,(exact_operating_point (tape_reads _) hp).mpr h⟩

theorem optimal (A : Set ℕ) {m : ℕ} (hm : 0 < m) :
    scores (board (tape A)) (tape A) m ↔
      ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+(m : ℤ) :=
  (sharp (tape_reads A) hm).1

theorem frozen_bound (b : Tape) (B : Set ℕ) {m : ℕ} (hm : 0 < m)
    (h : clears (output b) (tape B) m) : exactWidth B m :=
  sound (tape_reads _) b hm h

theorem frozen_with_error (b : Tape) (B : Set ℕ) {m q : ℕ} (hm : 0 < m)
    (h : clears (output b) (tape (padded B q)) m) : exactWidth B (m+2*q) :=
  robust b hm h

theorem optimal_responses (A : Set ℕ) {m : ℕ} (hm : 0 < m) :
    (∃ b, clears (output b) (tape A) m) ↔ scores (board (tape A)) (tape A) m :=
  agnostic (tape_reads A) hm

theorem at_half (A : Set ℕ) : scores (board (tape A)) (tape A) 0 ↔ A.Infinite :=
  baseline (tape_reads A)

theorem one_bit (b : Tape) (n : ℕ) :
    (output b n = offer n ∨ output b n = reserve n) ∧ output (savedBits b n) n = output b n :=
  ⟨arms b n,history b n⟩

theorem reads_prefix {a c : Tape} {n : ℕ} (h : ∀ i < clock n, a i = c i) :
    board a n = board c n :=
  causal h

theorem finite_samples (b : Tape) (n : ℕ) :
    sortedFrom (depth b n) (output b n).flatten ∧
    (output b n).length = depth b n ∧
    (0 < depth b n ∧ depth b n ≤ n+1) ∧
    (∀ s ∈ output b n, 2 * depth b n ≤ s.length) ∧
    (∀ i ∈ (output b n).flatten, i < clock n) :=
  ⟨(form _ _).1,(form _ _).2.1,depth_bounds _ _,(form _ _).2.2,finite_row _ _⟩

theorem increasing_size (b : Tape) (K : ℕ) :
    ∃ N, ∀ n ≥ N, K < (output b n).length ∧
      ∀ s ∈ output b n, K < s.length ∧ ∀ x ∈ s, K < x :=
  ordinary_growth b K

theorem budget (A : Set ℕ) {b : ℕ → ℕ} (hb : ∀ i, 0 < b i) :
    fitsBudget b A ↔ (if unlimited b then HasBoundedGaps (D_A A) else ¬nullDensity A) :=
  budget_split hb A

theorem slow (b w : ℕ → ℕ) (hb : unlimited b) (hw : grows w) :
    ∃ f, room b w f ∧ (∀ a n, (board a n).length ≤ b (f n)) ∧
       (∀ a n, ∀ i ∈ (board a n).flatten, i < f n) ∧
       (∀ a n, board a n = output (savedBits (readBit a) n) n) ∧
       (∀ A, erdos_332.answer A ↔ HasBoundedGaps (D_A A)) :=
  slow_cover hb hw

theorem simultaneous_deletion {A : Set ℕ} (h : nullDensity A)
    {r : ℕ → Panel} {K p : ℕ} (hk : ∀ n, (r n).length ≤ K)
    (hp : 0 < p) (ha : scores r (tape A) p) :
    ∃ B ⊆ A, scores r (tape B) (2*p) ∧ ∀ j, ∃ z, 0 < z ∧ hole B A z (j+1) :=
  cut_down h hp hk ha

theorem no_library (E : Library) (hv : valid E) :
    ∃ A, D_A A = Set.univ ∧ erdos_332.answer A ∧ ∀ i, ¬majorityAt (E i) (tape A) := by
  obtain ⟨A,h1,h2,h3,_⟩ := menu_fails hv (fun _ => 0)
  exact ⟨A,h1,h2,h3⟩

theorem no_fixed_tests (R : Rule) (hu : upward R) (hl : localRule R) (hs : reliable R) :
    ∃ A, D_A A = Set.univ ∧ ∀ p, ∃ C, ∀ n ≥ C, ¬R p n A := by
  obtain ⟨A,h1,h2,_⟩ := no_fixed hu hl hs (fun _ => 0)
  exact ⟨A,h1,h2⟩

theorem state_bound {Q : Type} [Finite Q] (M : Machine Q)
    (hs : ∀ p A, accepts M p A → HasBoundedGaps (D_A A)) (g : ℕ → ℕ) :
    ∃ A, D_A A = Set.univ ∧ erdos_332.answer A ∧ (∀ p, ¬accepts M p A) ∧
      ∃ (X : ℕ → Seed) (x : ℕ → ℕ), A = ladder X ∧ stepper X x ∧
        ∀ j, j+g j ≤ x j :=
  memory_limit M hs g

end Erdos332.Quota.Law

#print axioms Erdos332.Quota.Law.tape_reads
#print axioms Erdos332.Quota.Law.test_iff
#print axioms Erdos332.Quota.Law.bit_le
#print axioms Erdos332.Quota.Law.count_le
#print axioms Erdos332.Quota.Law.count_add
#print axioms Erdos332.Quota.Law.at_add
#print axioms Erdos332.Quota.Law.count_same
#print axioms Erdos332.Quota.Law.test_same
#print axioms Erdos332.Quota.Law.fold_ge
#print axioms Erdos332.Quota.Law.after_ge
#print axioms Erdos332.Quota.Law.after_gt
#print axioms Erdos332.Quota.Law.sorted_join
#print axioms Erdos332.Quota.Law.digits
#print axioms Erdos332.Quota.Law.sites_sorted
#print axioms Erdos332.Quota.Law.realize_pair
#print axioms Erdos332.Quota.Law.strip_shape
#print axioms Erdos332.Quota.Law.block_shape
#print axioms Erdos332.Quota.Law.cell_shape
#print axioms Erdos332.Quota.Law.pack_shape
#print axioms Erdos332.Quota.Law.bank_shape
#print axioms Erdos332.Quota.Law.pack_entry
#print axioms Erdos332.Quota.Law.bank_entry
#print axioms Erdos332.Quota.Law.split_gain
#print axioms Erdos332.Quota.Law.earn_one
#print axioms Erdos332.Quota.Law.earn_all
#print axioms Erdos332.Quota.Law.site_in
#print axioms Erdos332.Quota.Law.full_free
#print axioms Erdos332.Quota.Law.site_pay
#print axioms Erdos332.Quota.Law.strip_earn
#print axioms Erdos332.Quota.Law.block_earn
#print axioms Erdos332.Quota.Law.exact_target
#print axioms Erdos332.Quota.Law.block_pass
#print axioms Erdos332.Quota.Law.cell_pass
#print axioms Erdos332.Quota.Law.pack_pass
#print axioms Erdos332.Quota.Law.available
#print axioms Erdos332.Quota.Law.dry_tail
#print axioms Erdos332.Quota.Law.dry_move
#print axioms Erdos332.Quota.Law.strip_bound
#print axioms Erdos332.Quota.Law.block_bound
#print axioms Erdos332.Quota.Law.cell_bound
#print axioms Erdos332.Quota.Law.ceiling
#print axioms Erdos332.Quota.Law.sizes
#print axioms Erdos332.Quota.Law.scheduled
#print axioms Erdos332.Quota.Law.gate
#print axioms Erdos332.Quota.Law.output_code
#print axioms Erdos332.Quota.Law.depth_bounds
#print axioms Erdos332.Quota.Law.form
#print axioms Erdos332.Quota.Law.hits_record
#print axioms Erdos332.Quota.Law.first_at_size
#print axioms Erdos332.Quota.Law.escape
#print axioms Erdos332.Quota.Law.clock_grows
#print axioms Erdos332.Quota.Law.indices
#print axioms Erdos332.Quota.Law.arms
#print axioms Erdos332.Quota.Law.finite_row
#print axioms Erdos332.Quota.Law.output_same
#print axioms Erdos332.Quota.Law.causal
#print axioms Erdos332.Quota.Law.choose_dates
#print axioms Erdos332.Quota.Law.can_win
#print axioms Erdos332.Quota.Law.level_strict
#print axioms Erdos332.Quota.Law.move_free
#print axioms Erdos332.Quota.Law.sound
#print axioms Erdos332.Quota.Law.sharp
#print axioms Erdos332.Quota.Law.finite_zero
#print axioms Erdos332.Quota.Law.baseline
#print axioms Erdos332.Quota.Law.transferred
#print axioms Erdos332.Quota.Law.erdos_332
#print axioms Erdos332.Quota.Law.direct
#print axioms Erdos332.Quota.Law.agnostic
#print axioms Erdos332.Quota.Law.unpad
#print axioms Erdos332.Quota.Law.robust
#print axioms Erdos332.Quota.Law.freeze
#print axioms Erdos332.Quota.Law.no_cheating
#print axioms Erdos332.Quota.Law.exact_operating_point
#print axioms Erdos332.Quota.Law.ordinary_growth
#print axioms Erdos332.Quota.Law.distant_mono
#print axioms Erdos332.Quota.Law.distant_across
#print axioms Erdos332.Quota.Law.distant_not_good
#print axioms Erdos332.Quota.Law.late_pair
#print axioms Erdos332.Quota.Law.compact_nat
#print axioms Erdos332.Quota.Law.late_batch
#print axioms Erdos332.Quota.Law.finite_plus
#print axioms Erdos332.Quota.Law.finite_readings
#print axioms Erdos332.Quota.Law.new_pair
#print axioms Erdos332.Quota.Law.union_local
#print axioms Erdos332.Quota.Law.ladder_full
#print axioms Erdos332.Quota.Law.no_fixed
#print axioms Erdos332.Quota.Law.subcount
#print axioms Erdos332.Quota.Law.frozen_up
#print axioms Erdos332.Quota.Law.frozen_local
#print axioms Erdos332.Quota.Law.frozen_safe
#print axioms Erdos332.Quota.Law.menu_fails
#print axioms Erdos332.Quota.Law.no_prefixed_bits
#print axioms Erdos332.Quota.Law.pair_color
#print axioms Erdos332.Quota.Law.finite_choice
#print axioms Erdos332.Quota.Law.piece_known
#print axioms Erdos332.Quota.Law.piece_range
#print axioms Erdos332.Quota.Law.paste_eq
#print axioms Erdos332.Quota.Law.paste_path
#print axioms Erdos332.Quota.Law.cycle_up
#print axioms Erdos332.Quota.Law.cycle_local
#print axioms Erdos332.Quota.Law.extend_mark
#print axioms Erdos332.Quota.Law.spaced
#print axioms Erdos332.Quota.Law.pump
#print axioms Erdos332.Quota.Law.recurrent_edge
#print axioms Erdos332.Quota.Law.collapse
#print axioms Erdos332.Quota.Law.memory_limit
#print axioms Erdos332.Quota.Law.menu_hits
#print axioms Erdos332.Quota.Law.low_menu
#print axioms Erdos332.Quota.Law.menu_load
#print axioms Erdos332.Quota.Law.bad_count
#print axioms Erdos332.Quota.Law.row_fails
#print axioms Erdos332.Quota.Law.row_cut
#print axioms Erdos332.Quota.Law.simultaneous
#print axioms Erdos332.Quota.Law.difference_count
#print axioms Erdos332.Quota.Law.keep_step
#print axioms Erdos332.Quota.Law.keep_first
#print axioms Erdos332.Quota.Law.keep_last
#print axioms Erdos332.Quota.Law.renew
#print axioms Erdos332.Quota.Law.common_sites
#print axioms Erdos332.Quota.Law.cut_down
#print axioms Erdos332.Quota.Law.bad_holes
#print axioms Erdos332.Quota.Law.bounded_misses
#print axioms Erdos332.Quota.Law.apart_sets
#print axioms Erdos332.Quota.Law.limit_sum
#print axioms Erdos332.Quota.Law.density_good
#print axioms Erdos332.Quota.Law.as_filter
#print axioms Erdos332.Quota.Law.as_card
#print axioms Erdos332.Quota.Law.score_half
#print axioms Erdos332.Quota.Law.dense_support
#print axioms Erdos332.Quota.Law.bounded_iff
#print axioms Erdos332.Quota.Law.budget_split
#print axioms Erdos332.Quota.Law.unbounded_tail
#print axioms Erdos332.Quota.Law.slow_dates
#print axioms Erdos332.Quota.Law.history
#print axioms Erdos332.Quota.Law.slow_cover
#print axioms Erdos332.Quota.Law.main
#print axioms Erdos332.Quota.Law.optimal
#print axioms Erdos332.Quota.Law.frozen_bound
#print axioms Erdos332.Quota.Law.frozen_with_error
#print axioms Erdos332.Quota.Law.optimal_responses
#print axioms Erdos332.Quota.Law.at_half
#print axioms Erdos332.Quota.Law.one_bit
#print axioms Erdos332.Quota.Law.reads_prefix
#print axioms Erdos332.Quota.Law.finite_samples
#print axioms Erdos332.Quota.Law.increasing_size
#print axioms Erdos332.Quota.Law.budget
#print axioms Erdos332.Quota.Law.slow
#print axioms Erdos332.Quota.Law.simultaneous_deletion
#print axioms Erdos332.Quota.Law.no_library
#print axioms Erdos332.Quota.Law.no_fixed_tests
#print axioms Erdos332.Quota.Law.state_bound
