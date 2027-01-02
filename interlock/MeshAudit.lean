import MeshAnswer

/-! Independent type checks. All statements below are checked by conversion
or by the indicated proof term. They do not invoke a solver. -/
namespace Erdos332
open Interlock
set_option autoImplicit false

example (A : Set ℕ) :
    erdos_332.answer A → HasBoundedGaps (D_A A) := erdos_332 A

example (A : Set ℕ) :
    erdos_332.answer A ↔ ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, ∃ s ≥ n, Reach A C n s := Iff.rfl

example (A : Set ℕ) (C N r s : ℕ) :
    Step A C N r s ↔ ∃ X Y : Set ℕ, X.Finite ∧ Y.Finite ∧ X ⊆ A ∧ Y ⊆ A ∧
      (∀ x ∈ X, N ≤ x) ∧ (∀ y ∈ Y, N ≤ y) ∧ Mesh X Y C ∧
      (∃ x ∈ X, ∃ y ∈ Y, x ≤ y+r) ∧ (∃ x ∈ X, ∃ y ∈ Y, y+s ≤ x) := Iff.rfl

example (X Y : Set ℕ) (C : ℕ) :
    Mesh X Y C ↔ ∀ a b c d : ℕ, (a ∈ X ∧ b ∈ X ∧ a ≤ b) →
      (c ∈ Y ∧ d ∈ Y ∧ c ≤ d) →
      (∃ t ∈ X, t < a ∨ b < t) ∨ (∃ t ∈ Y, t < c ∨ d < t) →
      (∃ t ∈ X, (t < a ∧ a ≤ t+(d-c+C)) ∨ (b < t ∧ t ≤ b+(d-c+C))) ∨
      (∃ t ∈ Y, (t < c ∧ c ≤ t+(b-a+C)) ∨ (d < t ∧ t ≤ d+(b-a+C))) := Iff.rfl

example (A : Set ℕ) (C : ℕ) :
    Grow A C → 0 < C → ∀ z : ℤ, ∃ d : ℤ,
      Set.Infinite { (x,y) : ℕ × ℕ | x ∈ A ∧ y ∈ A ∧ (x:ℤ)-y=d } ∧
        z ≤ d ∧ d < z+C := @Grow.width A C

example (A : Set ℕ) :
    (∃ q : ℕ, 0 < q ∧ ∀ n : ℕ, ∃ H ≥ n, ∃ S : Finset ℕ,
      H ≤ q*S.card ∧ (∀ x ∈ S, x ∈ A ∧ 0 ≤ x) ∧
        ∃ u, ∀ x ∈ S, u ≤ x ∧ x < u+H) → erdos_332.answer A := @from_density A

example (A : Set ℕ) :
    erdos_332.answer A → ∃ B, D_A B = D_A A ∧ ¬ erdos_332.answer B :=
  @not_a_spectrum_test A

example (C : ℕ) :
    0 < C → erdos_332.answer (lattice C) ∧ ∀ w, Width (lattice C) w ↔ C ≤ w :=
  @on_grids C

example : Test (lattice 3) ∧ Width (lattice 3) 3 ∧ ¬ Width (lattice 3) 2 := threes

example (A : Set ℕ) (k : ℕ) (i g : ℕ → ℕ) :
    (g 0 = 0 ∧ (∀ j, g j < g (j+1)) ∧
      (∀ j, g (j+1) ≤ g j + baseline k (i j) + baseline k (i j+1)) ∧
      (∀ N j, Visit k A N (i j) (g j))) → erdos_332.answer A ∧ Width A (k+2) :=
  @from_rows A k i g

example (A : Set ℕ) (k : ℕ) (i g : ℕ → ℕ) (C : ℕ) :
    Series k A i g → Spaced A (k+2) → (Width A C ↔ k+2 ≤ C) :=
  @Series.exact_width A k C i g

example (C : ℕ) : ∃ U : ℕ → Set Tape, (∀ n, IsOpen (U n)) ∧
    {p : Tape | Grow (ones p) C} = ⋂ n, U n := gdelta C

end Erdos332

#print axioms Erdos332.mem_iff
#print axioms Erdos332.tails_iff
#print axioms Erdos332.Interlock.Mesh.symm
#print axioms Erdos332.Interlock.Miss.rev
#print axioms Erdos332.Interlock.ends
#print axioms Erdos332.Interlock.best_exists
#print axioms Erdos332.Interlock.between
#print axioms Erdos332.Interlock.no_next
#print axioms Erdos332.Interlock.proper
#print axioms Erdos332.Interlock.Mesh.finite_hit
#print axioms Erdos332.Interlock.Step.restrict
#print axioms Erdos332.Interlock.Reach.restrict
#print axioms Erdos332.Interlock.Grow.mono
#print axioms Erdos332.Interlock.Anchored.grow
#print axioms Erdos332.Interlock.Reach.hit
#print axioms Erdos332.Interlock.Grow.positive
#print axioms Erdos332.Interlock.Grow.window
#print axioms Erdos332.Interlock.Grow.width
#print axioms Erdos332.Interlock.Test.sufficient
#print axioms Erdos332.Interlock.Part.meet
#print axioms Erdos332.Interlock.Room.mesh
#print axioms Erdos332.Interlock.Room.symm
#print axioms Erdos332.Interlock.Room.single
#print axioms Erdos332.Interlock.Room.join
#print axioms Erdos332.Interlock.Bounds.single
#print axioms Erdos332.Interlock.Bounds.join
#print axioms Erdos332.Interlock.stride_next
#print axioms Erdos332.Interlock.nominal
#print axioms Erdos332.Interlock.Row.spec
#print axioms Erdos332.Interlock.paired
#print axioms Erdos332.Interlock.Visit.step
#print axioms Erdos332.Interlock.Series.grow
#print axioms Erdos332.Interlock.Series.width
#print axioms Erdos332.Interlock.Spaced.lower
#print axioms Erdos332.Interlock.power_bound
#print axioms Erdos332.Interlock.nominal_lb
#print axioms Erdos332.Interlock.separation
#print axioms Erdos332.Interlock.Row.spaced
#print axioms Erdos332.Interlock.Row.packet
#print axioms Erdos332.Interlock.Series.exact_width
#print axioms Erdos332.Interlock.always_fit
#print axioms Erdos332.Interlock.make_row
#print axioms Erdos332.Interlock.make_pair
#print axioms Erdos332.Interlock.tighten
#print axioms Erdos332.Interlock.Mesh.room
#print axioms Erdos332.Interlock.Isolated.stuck
#print axioms Erdos332.Interlock.Isolated.block
#print axioms Erdos332.Interlock.isolated_failure
#print axioms Erdos332.Interlock.base_high
#print axioms Erdos332.Interlock.base_increasing
#print axioms Erdos332.Interlock.distant
#print axioms Erdos332.Interlock.index_le
#print axioms Erdos332.Interlock.islands_fail
#print axioms Erdos332.Interlock.reflect_d
#print axioms Erdos332.Interlock.same_D
#print axioms Erdos332.Interlock.beyond_D
#print axioms Erdos332.Interlock.NextTo.larger
#print axioms Erdos332.Interlock.Single.mesh
#print axioms Erdos332.Interlock.one_list
#print axioms Erdos332.Interlock.grid_single
#print axioms Erdos332.Interlock.lattice_pass
#print axioms Erdos332.Interlock.lattice_exact
#print axioms Erdos332.Interlock.threes
#print axioms Erdos332.Interlock.Visit.weaken
#print axioms Erdos332.Interlock.realize
#print axioms Erdos332.Interlock.Reach.support
#print axioms Erdos332.Interlock.Grow.keep
#print axioms Erdos332.Interlock.bits_open
#print axioms Erdos332.Interlock.stage_open
#print axioms Erdos332.Interlock.gdelta
#print axioms Erdos332.Interlock.stuck
#print axioms Erdos332.Interlock.small_mesh
#print axioms Erdos332.Interlock.Stopped.forbid
#print axioms Erdos332.Interlock.Sparse.pack
#print axioms Erdos332.Interlock.gain
#print axioms Erdos332.Interlock.Positive.late
#print axioms Erdos332.Interlock.Positive.test
#print axioms Erdos332.erdos_332
#print axioms Erdos332.from_density
#print axioms Erdos332.not_a_spectrum_test
#print axioms Erdos332.on_grids
#print axioms Erdos332.from_rows
