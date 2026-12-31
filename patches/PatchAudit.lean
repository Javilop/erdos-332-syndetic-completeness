import PatchTriples

/-!
Theorems used in the paper. All occurrence data in the patch test are
observations of the entries. The controller test is a separate condition
using translated finite lists and has no distance search in its hypotheses.
-/
namespace Erdos332.Patch.Audit
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- A fixed sample size depending only on the input. All observations
are positive membership tests on single elements. -/
def erdos_332.answer : Set ℕ → Prop := fun A =>
  ∃ H ≥ 2, ∀ d : ℕ, ∀ F ⊆ fan 0 d, F.ncard = H →
    ∃ t : ℕ, 2 ≤ {x | x ∈ F ∧ t+x ∈ A}.ncard

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := by
  rintro ⟨H,hh,h⟩
  apply (quota (fun _ => True) (fun _ => 0) (by decide : 0 < 2) hh).mpr
    ⟨le_rfl,0,fun N => ⟨N,le_rfl,trivial,rfl⟩⟩ A
  exact fun d _ => h d

theorem together {ι : Type} [Finite ι] (A : ι → Set ℕ) (ha : ∀ i, erdos_332.answer (A i)) :
    HasBoundedGaps {z | ∀ i, z ∈ D_A (A i)} := by
  apply quota_joint
  intro i
  obtain ⟨H,_,h⟩ := ha i
  exact ⟨fun _ => True,fun _ => 0,H,2,le_rfl,fun d _ => h d,0,fun N => ⟨N,le_rfl,trivial,rfl⟩⟩

theorem classification (f : ℕ → Prop) (p : ℕ → ℕ) (H J M : ℕ) (hj : 0 < J) (hh : J ≤ H) :
    ((∀ A, samples A f p H J → HasBoundedGaps (D_A A)) ↔
      2 ≤ J ∧ ∃ q, ∀ N, ∃ d ≥ N, f d ∧ p d = q) ∧
    ((∀ A, samples A f p H J → ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+(M:ℤ)) ↔
      (H+1)/2 < J ∧ ∃ q, (∀ N, ∃ d ≥ N, f d ∧ p d = q) ∧ 3^q ≤ M) :=
  ⟨quota f p hj hh,quota_gap f p hh M⟩

theorem every_family (P : Set (Set ℕ)) (hf : ∀ F ∈ P, F.Finite ∧ 2 ≤ F.ncard) :
    (∀ A : Set ℕ, (∀ F ∈ P, ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A) →
      HasBoundedGaps (D_A A)) ↔
    ∀ T : Set ℕ, (∀ M : ℕ, ∃ t : ℕ, ∀ d : ℕ, t < d → d ≤ t+M → d ∈ T) →
      ∃ d : ℕ, ∀ N, ∃ F ∈ P, ∃ a ∈ F, ∃ b ∈ F, a < b ∧ b-a = d ∧ N < a ∧
        (∀ x ∈ F, a ≤ x ∧ x ≤ b) ∧ ∀ x ∈ F, ∀ y ∈ F, x < y → y-x ∈ T :=
  exactly P hf

theorem several_families {ι : Type} (P : ι → Set (Set ℕ)) (hf : ∀ i, finiteTests (P i)) :
    (∀ A : ι → Set ℕ, (∀ i, two (A i) (P i)) →
      HasBoundedGaps {z | ∀ i, z ∈ D_A (A i)}) ↔
    ∀ T : ι → Set ℕ, thick {d | ∃ i, d ∈ T i} → ∃ i, fixedSpan (P i) (T i) :=
  span_classification P hf

theorem graph (R : ℕ → ℕ → Prop) (hr : ∀ i, R i i) (sy : ∀ i j, R i j → R j i) :
    (∀ A, two A (triples (fun x y => ¬R x.sqrt y.sqrt)) → HasBoundedGaps (D_A A)) ↔
      ¬∃ g : ℕ → ℕ, StrictMono g ∧ ∀ i j, i ≠ j → R (g i) (g j) :=
  graph_classification R hr sy

/-- All occurrence data in the following width test use aligned blocks. -/
theorem sufficient (A : Set ℕ) (r M : ℕ) (hM : 0 < M)
    (peak : ∀ N, ∃ n ≥ N, r ≤ (deck A n).ncard)
    (control : ∀ n : ℕ, ∀ F ⊆ deck A n, r ≤ F.ncard →
      ∀ t : ℕ, t+M ≤ L n →
        ∃ W ∈ F, ∃ a ∈ W, ∃ b ∈ W, a+t < b ∧ b ≤ a+t+M) :
    ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+(M:ℤ) :=
  sound (r := r) peak hM control

theorem exact_at_cap (A : Set ℕ) (k : ℕ)
    (cap : ∃ N, ∀ n ≥ N, (deck A n).ncard ≤ k) :
    HasBoundedGaps (D_A A) ↔
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧ (∀ N, ∃ n ≥ N, r ≤ (deck A n).ncard) ∧
        ∃ M > 0, ∀ n : ℕ, ∀ F ⊆ deck A n, r ≤ F.ncard → covers F n M :=
  classified cap

theorem sharp_level (k : ℕ) :
    level k (certificate k) ∧
    (∀ Q : Set Tape, (∀ x, (∀ n, width (ones x) n ≤ k) → (x ∈ Q ↔ x ∈ locus)) →
      ¬level k Qᶜ) :=
  ⟨upper_level k,no_dual k⟩

def thin (A : Set ℕ) : Prop :=
  A ⊆ ternary ∧ BanachZero A ∧ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z=2*y → x=y

theorem sparse_images {A : Set ℕ} (h : ∃ f p, A = stack f p) : thin A := by
  obtain ⟨f,p,rfl⟩ := h
  have hh := subset_ternary f p
  exact ⟨hh,sparse hh,no_three hh⟩

theorem all_at_cap (k : ℕ) (P : Set Tape) (hp : level k P) :
    ∃ F : Tape → Tape, Continuous F ∧ F ⁻¹' locus = P ∧ separatedCases P F ∧
      (∀ x n, width (ones (F x)) n ≤ k) ∧ (∀ x, thin (ones (F x))) := by
  obtain ⟨F,hF,he,hs,hw,ht⟩ := at_cap_stack hp
  exact ⟨F,hF,he,hs,hw,fun x => sparse_images (ht x)⟩

theorem unknown_cap :
    PiThree boundedTest ∧ boundedTest ⊆ locus ∧
    (∀ x, (∃ k, limited (ones x) k) → (x ∈ boundedTest ↔ x ∈ locus)) ∧
    (∀ x, (∃ k, ∀ n, words (ones x) n ≤ k) → (x ∈ boundedTest ↔ x ∈ locus)) := by
  exact ⟨finite_complexity,fun x hx => ((boundedTest_eq x).mp hx).2,
    fun x h => (boundedTest_eq x).trans (and_iff_right h),fun _ h => bounded_words h⟩

theorem all_growing (g : ℕ → ℕ) (hg : ∀ M, ∃ N, ∀ n ≥ N, M ≤ g n)
    (P : Set Tape) (hp : SigmaThree P) :
    ∃ F : Tape → Tape, Continuous F ∧ F ⁻¹' locus = P ∧ separatedCases P F ∧
      (∀ x n, width (ones (F x)) n ≤ g n) ∧ (∀ x, thin (ones (F x))) := by
  obtain ⟨F,hF,he,hs,hw,ht⟩ := growing g hg hp
  exact ⟨F,hF,he,hs,hw,fun x => sparse_images (ht x)⟩

theorem ordinary_blocks (g : ℕ → ℕ) (hg : ∀ M, ∃ N, ∀ n ≥ N, M ≤ g n)
    (P : Set Tape) (hp : SigmaThree P) :
    ∃ F : Tape → Tape, Continuous F ∧ F ⁻¹' locus = P ∧ separatedCases P F ∧
      (∃ N, ∀ x n, N ≤ n → words (ones (F x)) n ≤ g n) ∧
      (∀ x, thin (ones (F x))) := by
  obtain ⟨F,hF,he,hs,hw,ht⟩ := aligned_hard g hg hp
  exact ⟨F,hF,he,hs,hw,fun x => sparse_images (ht x)⟩

theorem impossible (g : ℕ → ℕ) (hg : ∀ M, ∃ N, ∀ n ≥ N, M ≤ g n)
    (Q : Set Tape) (decides : ∀ x, (∃ N, ∀ n ≥ N, words (ones x) n ≤ g n) →
      (x ∈ Q ↔ HasBoundedGaps (D_A (ones x)))) : ¬ PiThree Q :=
  aligned_impossible g hg Q decides

/-- An exact criterion for *all* sets meeting a path of translated
templates, expressed just in terms of releases and resets. -/
theorem individual (emit : ℕ → Prop) (track : ℕ → ℕ) (Y : MatrixBits)
    (k : ℕ) (ht : ∀ d, emit d → track d < k) :
    (∀ A : Set ℕ,
      (∀ d, emit d → ∃ t : ℕ, ∀ a ∈ fan (reset Y (track d) d) d, t+a ∈ A) →
      HasBoundedGaps (D_A A)) ↔
    ∃ i < k, (∀ N, ∃ d ≥ N, emit d ∧ track d = i) ∧
      ¬ (∀ N, ∃ s ≥ N, Y (i,s) = true) :=
  transfer_any Y ht

theorem prescribed (emit : ℕ → Prop) (track : ℕ → ℕ) (Y : MatrixBits)
    (k : ℕ) (ht : ∀ d, emit d → track d < k) (M : ℕ) :
    (∀ A : Set ℕ,
      (∀ d, emit d → ∃ t : ℕ, ∀ a ∈ fan (reset Y (track d) d) d, t+a ∈ A) →
      ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+(M:ℤ)) ↔
    ∃ i < k, (∀ N, ∃ d ≥ N, emit d ∧ track d = i) ∧
      ∃ s, (∀ m ≥ s, Y (i,m) = false) ∧ 3^s ≤ M :=
  transfer_gap Y ht M

end
end Erdos332.Patch.Audit

#print axioms Erdos332.Patch.size
#print axioms Erdos332.Patch.grow
#print axioms Erdos332.Patch.pos
#print axioms Erdos332.Patch.offset
#print axioms Erdos332.Patch.finite_deck
#print axioms Erdos332.Patch.mono
#print axioms Erdos332.Patch.full
#print axioms Erdos332.Patch.sound
#print axioms Erdos332.Patch.sufficient
#print axioms Erdos332.Patch.maximal
#print axioms Erdos332.Patch.classified
#print axioms Erdos332.Patch.bounded_words
#print axioms Erdos332.Patch.aligned_hard
#print axioms Erdos332.Patch.aligned_impossible
#print axioms Erdos332.Patch.Audit.erdos_332
#print axioms Erdos332.Patch.Audit.together
#print axioms Erdos332.Patch.Audit.classification
#print axioms Erdos332.Patch.Audit.every_family
#print axioms Erdos332.Patch.Audit.several_families
#print axioms Erdos332.Patch.Audit.graph
#print axioms Erdos332.Patch.Audit.sufficient
#print axioms Erdos332.Patch.Audit.exact_at_cap
#print axioms Erdos332.Patch.Audit.sharp_level
#print axioms Erdos332.Patch.Audit.sparse_images
#print axioms Erdos332.Patch.Audit.all_at_cap
#print axioms Erdos332.Patch.Audit.unknown_cap
#print axioms Erdos332.Patch.Audit.all_growing
#print axioms Erdos332.Patch.Audit.ordinary_blocks
#print axioms Erdos332.Patch.Audit.impossible
#print axioms Erdos332.Patch.Audit.individual
#print axioms Erdos332.Patch.Audit.prescribed
#print axioms Erdos332.Patch.finite_words
#print axioms Erdos332.Patch.reading
#print axioms Erdos332.Patch.word_bound
#print axioms Erdos332.Patch.stack_bound
#print axioms Erdos332.Patch.aligned_test
#print axioms Erdos332.Patch.boundedTest_eq
#print axioms Erdos332.Patch.g_inter
#print axioms Erdos332.Patch.g_closed
#print axioms Erdos332.Patch.g_unbounded
#print axioms Erdos332.Patch.miss_criterion
#print axioms Erdos332.Patch.g_miss
#print axioms Erdos332.Patch.finite_complexity
#print axioms Erdos332.Patch.flip
#print axioms Erdos332.Patch.avoid_multiple
#print axioms Erdos332.Patch.double_free
#print axioms Erdos332.Patch.force
#print axioms Erdos332.Patch.sample_bound
#print axioms Erdos332.Patch.path_width
#print axioms Erdos332.Patch.grid_gap
#print axioms Erdos332.Patch.clear_eq
#print axioms Erdos332.Patch.reset_bound
#print axioms Erdos332.Patch.path_gap
#print axioms Erdos332.Patch.startFan
#print axioms Erdos332.Patch.shortFan
#print axioms Erdos332.Patch.noFan
#print axioms Erdos332.Patch.divFan
#print axioms Erdos332.Patch.splitFan
#print axioms Erdos332.Patch.realize
#print axioms Erdos332.Patch.pin_shift
#print axioms Erdos332.Patch.pin_half
#print axioms Erdos332.Patch.pin_misses
#print axioms Erdos332.Patch.put_pair
#print axioms Erdos332.Patch.avoids
#print axioms Erdos332.Patch.islands_zero
#print axioms Erdos332.Patch.seen
#print axioms Erdos332.Patch.on_prefix
#print axioms Erdos332.Patch.openU
#print axioms Erdos332.Patch.openV
#print axioms Erdos332.Patch.bounded_records
#print axioms Erdos332.Patch.upper_level
#print axioms Erdos332.Patch.many_handles
#print axioms Erdos332.Patch.many_pairs
#print axioms Erdos332.Patch.pair_overlap
#print axioms Erdos332.Patch.majority
#print axioms Erdos332.Patch.ones_readout
#print axioms Erdos332.Patch.localBits
#print axioms Erdos332.Patch.sameReset
#print axioms Erdos332.Patch.transport
#print axioms Erdos332.Patch.read_continuous
#print axioms Erdos332.Patch.separation
#print axioms Erdos332.Patch.at_cap_stack
#print axioms Erdos332.Patch.at_cap
#print axioms Erdos332.Patch.growing
#print axioms Erdos332.Patch.slow
#print axioms Erdos332.Patch.no_slow_test
#print axioms Erdos332.Patch.one_hit
#print axioms Erdos332.Patch.quota
#print axioms Erdos332.Patch.quota_gap
#print axioms Erdos332.Patch.quota_joint
#print axioms Erdos332.Patch.extend_free
#print axioms Erdos332.Patch.ramsey
#print axioms Erdos332.Patch.weaken_floor
#print axioms Erdos332.Patch.combine
#print axioms Erdos332.Patch.all_good
#print axioms Erdos332.Patch.several
#print axioms Erdos332.Patch.simultaneous
#print axioms Erdos332.Patch.fan_finite
#print axioms Erdos332.Patch.fan_expand
#print axioms Erdos332.Patch.shift_size
#print axioms Erdos332.Patch.sample_late
#print axioms Erdos332.Patch.sample_full
#print axioms Erdos332.Patch.sample_pair
#print axioms Erdos332.Patch.frozen
#print axioms Erdos332.Patch.reset_high
#print axioms Erdos332.Patch.calm
#print axioms Erdos332.Patch.count
#print axioms Erdos332.Patch.good
#print axioms Erdos332.Patch.extract
#print axioms Erdos332.Patch.signal_iff
#print axioms Erdos332.Patch.extent
#print axioms Erdos332.Patch.separate
#print axioms Erdos332.Patch.high
#print axioms Erdos332.Patch.same
#print axioms Erdos332.Patch.slice
#print axioms Erdos332.Patch.small_core
#print axioms Erdos332.Patch.interior
#print axioms Erdos332.Patch.shape
#print axioms Erdos332.Patch.endpoints
#print axioms Erdos332.Patch.span_iff
#print axioms Erdos332.Patch.span_classification
#print axioms Erdos332.Patch.exactly
#print axioms Erdos332.Patch.extendFan
#print axioms Erdos332.Patch.subset_ternary
#print axioms Erdos332.Patch.mid
#print axioms Erdos332.Patch.no_three
#print axioms Erdos332.Patch.fan_count
#print axioms Erdos332.Patch.residue
#print axioms Erdos332.Patch.interval_count
#print axioms Erdos332.Patch.sparse
#print axioms Erdos332.Patch.reach
#print axioms Erdos332.Patch.late
#print axioms Erdos332.Patch.spectrum
#print axioms Erdos332.Patch.criterion
#print axioms Erdos332.Patch.evalOpen_isOpen
#print axioms Erdos332.Patch.diagonal_level
#print axioms Erdos332.Patch.pullback
#print axioms Erdos332.Patch.no_dual
#print axioms Erdos332.Patch.self_contains
#print axioms Erdos332.Patch.subgroup
#print axioms Erdos332.Patch.inherited
#print axioms Erdos332.Patch.transfer_gap
#print axioms Erdos332.Patch.transfer_any
#print axioms Erdos332.Patch.finite_triples
#print axioms Erdos332.Patch.span_triples
#print axioms Erdos332.Patch.triples_iff
#print axioms Erdos332.Patch.clique_avoids
#print axioms Erdos332.Patch.chain_in
#print axioms Erdos332.Patch.graph_classification
#print axioms Erdos332.Patch.obstruction
#print axioms Erdos332.Patch.cutoffs
#print axioms Erdos332.Patch.install
#print axioms Erdos332.Patch.law_positive
#print axioms Erdos332.Patch.law_counter
#print axioms Erdos332.Patch.universal
