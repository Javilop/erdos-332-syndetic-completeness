import RayAnswer
import RayRows

/-! The two end-to-end statements below retype the inputs, the integer
interval and infinite ordered-pair condition without the helper predicates. -/
namespace Erdos332
open Rays Set
open scoped Classical
set_option autoImplicit false

example (A : Set ℕ) :
    erdos_332.answer A → HasBoundedGaps (D_A A) := erdos_332 A

example (A : Set ℕ) (B : ℕ → ℕ → ℕ) :
    (∀ h : ℕ, 0 < h → ∃ (r m : ℕ) (u v : ℝ) (E F : Finset ℕ),
      0 ≤ u ∧ u ≤ v ∧ 1 ≤ (v-u)*(m:ℝ)^2 ∧ (v-u)*(m:ℝ)^2 ≤ 4 ∧
      32*h*(E.card+F.card+1) ≤ m ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ h*m → i ∉ E → B r i + i + ⌈u * (i:ℝ)^2⌉₊ ∈ A) ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ h*m → t ∉ F → B r t + t + ⌈v * (t:ℝ)^2⌉₊ ∈ A)) →
    ∀ z : ℤ, ∃ d : ℤ, Set.Infinite { (a,b) : ℕ × ℕ |
      a ∈ A ∧ b ∈ A ∧ (a : ℤ) - (b : ℤ) = d } ∧ z ≤ d ∧ d < z+2 :=
  @Rays.two A B

example (B : Table) :
    (∃ U : ℕ → Set Tape, (∀ h, IsOpen (U h)) ∧
        {x : Tape | passes (ones x) B} = ⋂ h, U h) ∧
    ¬ (∃ U : ℕ → Set Tape, (∀ h, IsOpen (U h)) ∧ locus = ⋂ h, U h) :=
  strict_drop B

example (A : Set ℕ) (B : Table) :
    anchored A B → D_A A = univ := @Rays.all A B

example (A : Set ℕ) (B : Table) :
    passes A B → ∀ h, ∃ N, Orbit.prefixTest (Orbit.bit A) h 2 N := @rows_two A B

example (α : ℝ) (s : ℕ → ℕ) :
    (∀ i, s i + i + 1 ≤ s (i+1)) → 0 ≤ α →
    ((∀ H : ℕ, 0 < H → ∃ n k : ℕ, H ≤ k ∧ H*k ≤ n ∧
      s n + 1 ∈ islands s α ∧ s (n+k) + 1 ∈ islands s α) ↔
    ∀ (Q : ℕ) (ε : ℝ), 0 < ε → ∃ p q : ℕ, Q ≤ q ∧
      0 < |α*q-p| ∧ (q:ℝ)*|α*q-p| < ε) :=
  fun hs ha => twoBits_iff hs ha

example (α : ℝ) (s : ℕ → ℕ) :
    (∀ i, s i + i + 1 ≤ s (i+1)) → 0 ≤ α → twoBits s (islands s α) →
    D_A {z | ∃ n : ℕ, 1 ≤ n ∧ (z = s n ∨
      z = s n + ⌈(n:ℝ)*|α*n - (⌊α*n + 1/2⌋₊:ℝ)|⌉₊)} = univ :=
  fun hs ha ht => read_two hs ha ht

example (α : ℝ) :
    small α → 1 ≤ α →
    D_A ((range fun n : ℕ => n^2) ∪ (range fun n : ℕ => ⌈(α*(n:ℝ))^2⌉₊)) = univ :=
  @squares_full α

example {α : ℝ} (ha : small α) (ha1 : 1 ≤ α) :
    erdos_332.answer (squares α) := ray_answer_squares ha ha1

example {α : ℝ} (ha : 0 ≤ α)
    (hy : twoBits geometric (islands geometric α)) :
    erdos_332.answer (islands geometric α) := ray_answer_islands ha hy

end Erdos332

#print axioms Erdos332.mem_iff
#print axioms Erdos332.tails_iff
#print axioms Erdos332.not_pi_locus
#print axioms Erdos332.Orbit.sharp
#print axioms Erdos332.Rays.slow
#print axioms Erdos332.Rays.late
#print axioms Erdos332.Rays.survives
#print axioms Erdos332.Rays.rounding
#print axioms Erdos332.Rays.positive
#print axioms Erdos332.Rays.every_window
#print axioms Erdos332.Rays.bounded
#print axioms Erdos332.Rays.finite_open
#print axioms Erdos332.Rays.check_open
#print axioms Erdos332.Rays.gdelta
#print axioms Erdos332.Rays.two
#print axioms Erdos332.Rays.anchored.passes
#print axioms Erdos332.Rays.lower_anchor
#print axioms Erdos332.Rays.upper_anchor
#print axioms Erdos332.Rays.anchored.pair
#print axioms Erdos332.Rays.all
#print axioms Erdos332.Rays.scale
#print axioms Erdos332.Rays.select
#print axioms Erdos332.Rays.both
#print axioms Erdos332.Rays.nearest
#print axioms Erdos332.Rays.spread
#print axioms Erdos332.Rays.islands_pass
#print axioms Erdos332.Rays.islands_full
#print axioms Erdos332.Rays.base_value
#print axioms Erdos332.Rays.near_square
#print axioms Erdos332.Rays.squares_pass
#print axioms Erdos332.Rays.squares_full
#print axioms Erdos332.Rays.forward
#print axioms Erdos332.Rays.one_bounds
#print axioms Erdos332.Rays.integer_sep
#print axioms Erdos332.Rays.no_zero
#print axioms Erdos332.Rays.reverse
#print axioms Erdos332.Rays.burst_iff
#print axioms Erdos332.Rays.burst_full
#print axioms Erdos332.Rays.starts
#print axioms Erdos332.Rays.small_offset
#print axioms Erdos332.Rays.site_iff
#print axioms Erdos332.Rays.twoBits_iff
#print axioms Erdos332.Rays.read_two
#print axioms Erdos332.Rays.pi_of_gdelta
#print axioms Erdos332.Rays.strict_drop
#print axioms Erdos332.Rays.geometric_sep
#print axioms Erdos332.Rays.anchored.reindex
#print axioms Erdos332.Rays.menu_square
#print axioms Erdos332.Rays.menu_island
#print axioms Erdos332.erdos_332
#print axioms Erdos332.ray_answer_squares
#print axioms Erdos332.ray_answer_islands
#print axioms Erdos332.ray_answer_strict
#print axioms Erdos332.Rays.rows_two
#print axioms Erdos332.Rays.rows_one
#print axioms Erdos332.Rays.island_rows
#print axioms Erdos332.Rays.square_rows
