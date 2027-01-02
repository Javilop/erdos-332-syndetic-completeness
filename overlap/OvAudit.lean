import OvAnswer
import OvWide6
import OvGrid
import OvEndpoints

/-! Independent type checks. The first large statement expands the trace
test into scalar coordinate sums, then gives the signed FC conclusion.
The final statement concerns all families of sets, not just this test. -/
namespace Erdos332
open Finset Overlap
open scoped Classical
set_option autoImplicit false

example (A : Set ℕ) :
    erdos_332.answer A → HasBoundedGaps (D_A A) := erdos_332 A

example (A : Set ℕ) (b : ℝ) :
    (∀ H : ℕ, 0 < H → ∃ (m : ℕ) (u v : ℕ → ℕ → ℝ),
      ((∀ s k : ℕ, 0 < k → s+k ≤ H →
        (∑ d ∈ range m, (∑ i ∈ range k, v (s+i) d)*(∑ i ∈ range k, v (s+i) d)) +
          (k:ℝ)^2 ≤
        ∑ d ∈ range m, (∑ i ∈ range k, u (s+i) d)*(∑ i ∈ range k, u (s+i) d)) ∧
      (∃ (F : Finset ℕ), (∀ a ∈ F, a ∈ A ∧ H ≤ a) ∧
        ∃ (r t : ℝ), 0 < r ∧ 0 < t ∧
        ∀ i j : ℕ, i ≤ j → j < H →
          (∑ d ∈ range m, u i d * u j d) - (∑ d ∈ range m, v i d * v j d) =
          if i=j then t else r*((F.filter fun x => x+(j-i) ∈ F).card:ℝ))) ∧
      (∑ i ∈ range H, ∑ d ∈ range m, u i d * u i d) ≤ H*b) →
    ∃ M : ℕ, M > 0 ∧ ∀ z : ℤ, ∃ d : ℤ,
      Set.Infinite { (a,c) : ℕ × ℕ | a ∈ A ∧ c ∈ A ∧ (a:ℤ)-c=d } ∧
        z ≤ d ∧ d < z+M := @Overlap.valid A b

example (A : Set ℕ) :
    erdos_332.answer A ↔ ∀ H : ℕ, 0 < H → ∃ (m : ℕ) (u v : Row),
      frame A H m u v ∧ (∑ i ∈ range H, en m (u i)) ≤ H*(2:ℝ) := Iff.rfl

example (A : Set ℕ) (s j : ℕ → ℕ) :
    (∀ n, n ≤ s n) → (∀ n, s n ∈ A) → (∀ n, s n + j n ∈ A) →
    (∀ d : ℕ, 0 < d → ∀ N, ∃ n ≥ N, j n = d) → erdos_332.answer A :=
  overlap_answer_islands s j

example (A : Set ℕ) :
    Overlap.test A 1 ↔ ∀ d : ℕ, 0 < d → (d:ℤ) ∈ D_A A := cost_one A

example (A : Set ℕ) :
    (∀ d : ℕ, 0 < d → d%2=0 → (d:ℤ) ∈ D_A A) → erdos_332.answer A :=
  even_coverage

example (A : Set ℕ) :
    (∀ d : ℕ, d%2=1 → (d:ℤ) ∈ D_A A) →
    (∀ k : ℕ, 0 < k → (2*(k:ℤ)) ∉ D_A A) →
    erdos_332.answer A ∧ ∀ b : ℝ, Overlap.test A b → 2 ≤ b := sharp_odd

example (A : Set ℕ) (b : ℝ) (n : ℕ) (p : ℕ → ℕ) :
    Overlap.test A b →
    (∀ i j, i < j → j < n → p i < p j ∧ (↑(p j)-↑(p i):ℤ) ∉ D_A A) →
    n*(2-b) ≤ 1 := @trace_bound A b n p

example :
    ∃ U : ℕ → Set Tape, (∀ n, IsOpen (U n)) ∧
      {x : Tape | erdos_332.answer (ones x)} = ⋂ n, U n := overlap_answer_form

example (A : Set ℕ) :
    (∀ n : ℕ, ∃ H, n < H ∧
      ∃ (F : Finset ℕ) (r : ℝ) (m : ℕ) (u v : Row),
        (∀ x ∈ F, x ∈ A ∧ H ≤ x) ∧ F.card ≤ 6*H^2 ∧ 0 < r ∧
        rich m H u v ∧
        (∀ i j, i ≤ j → j < H →
          dot m (u i) (u j) - dot m (v i) (v j) =
            if i = j then r*H else r*(hits F (j-i) : ℝ)) ∧
        (∑ i ∈ range H, en m (u i)) ≤ H*2) → HasBoundedGaps (D_A A) :=
  @grid_valid A

example (A : Set ℕ) (p l : ℕ → ℕ) :
    (∀ n, n ≤ p n) → (∀ n, p n ∈ A) → (∀ n, p n + l n ∈ A) →
    (∀ d : ℕ, 0 < d → ∀ N, ∃ n ≥ N, l n = d) → grid A :=
  grid_islands p l

example : ∀ w : ℕ, ∃ (A : Set ℕ) (z : ℤ),
    (∀ R : ℕ, ∃ B : ℕ, ∀ b ≥ B, ∃ x y : ℕ,
      ∀ a ∈ A, b ≤ a → a ≤ b+R → a = x ∨ a = y) ∧
    erdos_332.answer A ∧ grid A ∧ HasBoundedGaps (D_A A) ∧
    ∀ d ∈ D_A A, z ≤ d → z+(w:ℤ) ≤ d := Cycle.thin_unbounded

example (F : Set Tape) :
    (∃ P : Set Tape, F ⊆ P ∧
      (∀ x ∈ P, ∀ y : Tape, (∃ n : ℕ, ∀ i ≥ n, x i = y i) → y ∈ P) ∧
      (∃ U : ℕ → Set Tape, (∀ n, IsOpen (U n)) ∧ P = ⋂ n, U n) ∧
      P ⊆ {x : Tape | HasBoundedGaps (D_A (ones x))}) ↔
    ∀ S : Set ℤ, (∀ n : ℕ, ∃ y ∈ F, ∀ d ∈ D_A (ones y), d.natAbs ≤ n → d ∈ S) →
      HasBoundedGaps S := Reach.classification F

end Erdos332

#print axioms Erdos332.mem_iff
#print axioms Erdos332.tails_iff
#print axioms Erdos332.has_prefix
#print axioms Erdos332.Overlap.flipDot
#print axioms Erdos332.Overlap.dot_add
#print axioms Erdos332.Overlap.en_add
#print axioms Erdos332.Overlap.en_nonneg
#print axioms Erdos332.Overlap.weighted
#print axioms Erdos332.Overlap.pair_bound
#print axioms Erdos332.Overlap.seg_add
#print axioms Erdos332.Overlap.seg_one
#print axioms Erdos332.Overlap.seg_pair
#print axioms Erdos332.Overlap.seg_dot
#print axioms Erdos332.Overlap.concat
#print axioms Erdos332.Overlap.cap_mul
#print axioms Erdos332.Overlap.block_zero
#print axioms Erdos332.Overlap.split_loss
#print axioms Erdos332.Overlap.drop
#print axioms Erdos332.Overlap.positive_void
#print axioms Erdos332.Overlap.get_holes
#print axioms Erdos332.Overlap.zero_hits
#print axioms Erdos332.Overlap.frame.zero
#print axioms Erdos332.Overlap.initial
#print axioms Erdos332.Overlap.fall
#print axioms Erdos332.Overlap.floor_cost
#print axioms Erdos332.Overlap.cost_two
#print axioms Erdos332.Overlap.iter
#print axioms Erdos332.Overlap.sound
#print axioms Erdos332.Overlap.add_pair
#print axioms Erdos332.Overlap.append_gap
#print axioms Erdos332.Overlap.bounded_profile
#print axioms Erdos332.Overlap.realize
#print axioms Erdos332.Overlap.lower
#print axioms Erdos332.Overlap.raise
#print axioms Erdos332.Overlap.full
#print axioms Erdos332.Overlap.islands
#print axioms Erdos332.Overlap.zebra_dot
#print axioms Erdos332.Overlap.stripe_dot
#print axioms Erdos332.Overlap.zebra_energy
#print axioms Erdos332.Overlap.stripe_alt
#print axioms Erdos332.Overlap.stripe_energy
#print axioms Erdos332.Overlap.odd_coverage
#print axioms Erdos332.Overlap.clear_at
#print axioms Erdos332.Overlap.frame.orthogonal
#print axioms Erdos332.Overlap.frame.packed
#print axioms Erdos332.Overlap.dot_seg
#print axioms Erdos332.Overlap.point_bound
#print axioms Erdos332.Overlap.shift_bound
#print axioms Erdos332.Overlap.mean_lower
#print axioms Erdos332.Overlap.squeeze
#print axioms Erdos332.Overlap.for_each_length
#print axioms Erdos332.Overlap.packing_bound
#print axioms Erdos332.Overlap.infinite_cost
#print axioms Erdos332.Overlap.join_dot
#print axioms Erdos332.Overlap.pile_dot
#print axioms Erdos332.Overlap.pull_div
#print axioms Erdos332.Overlap.blend_dot
#print axioms Erdos332.Overlap.blend_seg
#print axioms Erdos332.Overlap.blend_rich
#print axioms Erdos332.Overlap.test_of_passes
#print axioms Erdos332.Overlap.frame.blend
#print axioms Erdos332.Overlap.shifted_sum
#print axioms Erdos332.Overlap.spread
#print axioms Erdos332.Overlap.valid
#print axioms Erdos332.Overlap.trace_bound
#print axioms Erdos332.Overlap.trace_lower
#print axioms Erdos332.Overlap.extreme
#print axioms Erdos332.Overlap.sharp_odd
#print axioms Erdos332.Overlap.first_jump
#print axioms Erdos332.Overlap.cost_one
#print axioms Erdos332.Overlap.same_dot
#print axioms Erdos332.Overlap.even_coverage
#print axioms Erdos332.Overlap.sample_open
#print axioms Erdos332.Overlap.paid_open
#print axioms Erdos332.Overlap.gdelta
#print axioms Erdos332.Overlap.fixed_paid
#print axioms Erdos332.Overlap.grid_valid
#print axioms Erdos332.Overlap.fixed_odd
#print axioms Erdos332.Overlap.grid_odd
#print axioms Erdos332.Overlap.grid_islands
#print axioms Erdos332.Overlap.grid_open
#print axioms Erdos332.Reach.mono_gaps
#print axioms Erdos332.Reach.finite_tail
#print axioms Erdos332.Reach.transfer
#print axioms Erdos332.Reach.envelope_stable
#print axioms Erdos332.Reach.stage_open
#print axioms Erdos332.Reach.envelope_simple
#print axioms Erdos332.Reach.sufficient
#print axioms Erdos332.Reach.extend
#print axioms Erdos332.Reach.chain
#print axioms Erdos332.Reach.fuse
#print axioms Erdos332.Reach.classification
#print axioms Erdos332.erdos_332
#print axioms Erdos332.overlap_answer_islands
#print axioms Erdos332.overlap_answer_odd
#print axioms Erdos332.overlap_answer_form
#print axioms Erdos332.Overlap.Cycle.only_one
#print axioms Erdos332.Overlap.Cycle.align
#print axioms Erdos332.Overlap.Cycle.short
#print axioms Erdos332.Overlap.Cycle.copy
#print axioms Erdos332.Overlap.Cycle.row
#print axioms Erdos332.Overlap.Cycle.basic
#print axioms Erdos332.Overlap.Cycle.cross_unit
#print axioms Erdos332.Overlap.Cycle.own
#print axioms Erdos332.Overlap.Cycle.subtract
#print axioms Erdos332.Overlap.Cycle.positive_dot
#print axioms Erdos332.Overlap.Cycle.top_cost
#print axioms Erdos332.Overlap.Cycle.raw
#print axioms Erdos332.Overlap.Cycle.tuned
#print axioms Erdos332.Overlap.Cycle.price
#print axioms Erdos332.Overlap.Cycle.match_dot
#print axioms Erdos332.Overlap.Cycle.block
#print axioms Erdos332.Overlap.Cycle.mass_le
#print axioms Erdos332.Overlap.Cycle.mass_diag
#print axioms Erdos332.Overlap.Cycle.slide
#print axioms Erdos332.Overlap.Cycle.occurs
#print axioms Erdos332.Overlap.Cycle.gap
#print axioms Erdos332.Overlap.Cycle.energy
#print axioms Erdos332.Overlap.Cycle.profile_eq
#print axioms Erdos332.Overlap.Cycle.fixed_multiple
#print axioms Erdos332.Overlap.Cycle.all_grid
#print axioms Erdos332.Overlap.Cycle.all_trace
#print axioms Erdos332.Overlap.Cycle.unbounded
#print axioms Erdos332.Overlap.Cycle.isolated
#print axioms Erdos332.Overlap.Cycle.thin_copy
#print axioms Erdos332.Overlap.Cycle.thin_unbounded
