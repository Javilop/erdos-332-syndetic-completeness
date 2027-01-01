import OrbBridge

/-! Independent retyping of the matrix and the interval test in OrbBridge.
Here the links to the original question and the central finite theorems
are made explicit before the audit of every theorem in the package. -/

namespace Erdos332
open Orbit
open scoped Classical
set_option autoImplicit false

example (A : Set ℕ) :
    erdos_332.answer A → HasBoundedGaps (D_A A) := erdos_332 A

example (A : Set ℕ) :
    HasBoundedGaps (D_A A) → erdos_332.answer A := erdos_332.converse A

example (A : Set ℕ) (m : ℕ) :
    (∀ h : ℕ, rowTest A h m) ↔
    ∀ z : ℤ, ∃ d : ℤ, Set.Infinite { (a,b) : ℕ × ℕ |
      a ∈ A ∧ b ∈ A ∧ (a : ℤ) - (b : ℤ) = d } ∧ z ≤ d ∧ d < z + (m : ℤ) :=
  paper A m

example (A : Set ℕ) (h : ℕ) :
    ∃ p, 0 < p ∧ p ≤ limitPeriod (Fintype.card (Core (readAt (bit A) h))) ∧
      ∃ u : Tape, repeats u p ∧
        (∀ w : Word h, (∃ i, readAt u h i = w) ↔ recurrent (readAt (bit A) h) w) ∧
        ∀ m, width A m → covers u p m := Orbit.extract A h

example {V : Type} [Fintype V] [Nonempty V] {E : V → V → Prop} (hc : connected E) :
    ∃ m, 0 < m ∧ m+m ≤ limitPeriod (Fintype.card V) ∧ ∃ z, universal E m z :=
  universal_cycle hc

example (q : ℕ) : limitPeriod q = 2^25*q^20 := limit_formula q

example {V : Type} [Fintype V] {E : V → V → Prop} {o : V} {p : ℕ} (hc : connected E)
    (ho : link E o o p) (hp : 0 < p) (b : V → Bool) (m : ℕ) :
    demand E b m ↔ ∀ t < 2*(Fintype.card V*p)+p,
      ∃ d, t ≤ d ∧ d < t+m ∧ ∃ x y, b x = true ∧ b y = true ∧ link E x y d :=
  finite_scan hc ho hp b m

example {g : ℕ → ℕ} (hv : visits g) (hg : ∀ i, g i ≤ i+1) :
    ∀ h, test (bit (archipelago site g)) h 1 := sparse_circles hv hg

example (d : ℤ) : d ∈ D_A (archipelago site schedule) := all_lags d

end Erdos332

#print axioms Erdos332.mem_iff
#print axioms Erdos332.Orbit.stride_pos
#print axioms Erdos332.Orbit.wheel_pos
#print axioms Erdos332.Orbit.index_bounds
#print axioms Erdos332.Orbit.special_bounds
#print axioms Erdos332.Orbit.unique_difference
#print axioms Erdos332.Orbit.eq_small
#print axioms Erdos332.Orbit.nonvertical
#print axioms Erdos332.Orbit.paint_period
#print axioms Erdos332.Orbit.pure_ink
#print axioms Erdos332.Orbit.lane_ink
#print axioms Erdos332.Orbit.ink_lt
#print axioms Erdos332.Orbit.paint_lt
#print axioms Erdos332.Orbit.slide
#print axioms Erdos332.Orbit.all_colours
#print axioms Erdos332.Orbit.left_of_splice
#print axioms Erdos332.Orbit.right_of_splice
#print axioms Erdos332.Orbit.walk.join
#print axioms Erdos332.Orbit.link.join
#print axioms Erdos332.Orbit.link.id
#print axioms Erdos332.Orbit.link.repeatN
#print axioms Erdos332.Orbit.link.on_word
#print axioms Erdos332.Orbit.walk.cut
#print axioms Erdos332.Orbit.visit_two
#print axioms Erdos332.Orbit.collision
#print axioms Erdos332.Orbit.short
#print axioms Erdos332.Orbit.little_loop
#print axioms Erdos332.Orbit.pad_equal
#print axioms Erdos332.Orbit.reach_left
#print axioms Erdos332.Orbit.reach_right
#print axioms Erdos332.Orbit.return_phase
#print axioms Erdos332.Orbit.middle
#print axioms Erdos332.Orbit.carry
#print axioms Erdos332.Orbit.close_right
#print axioms Erdos332.Orbit.one_slot
#print axioms Erdos332.Orbit.two_slots
#print axioms Erdos332.Orbit.repeats.many
#print axioms Erdos332.Orbit.repeats.reduce
#print axioms Erdos332.Orbit.all_orders
#print axioms Erdos332.Orbit.at_block
#print axioms Erdos332.Orbit.reel_repeats
#print axioms Erdos332.Orbit.reel_edges
#print axioms Erdos332.Orbit.dictionary
#print axioms Erdos332.Orbit.wheel_big
#print axioms Erdos332.Orbit.pool
#print axioms Erdos332.Orbit.hosts.cover
#print axioms Erdos332.Orbit.limit_formula
#print axioms Erdos332.Orbit.limit_mono
#print axioms Erdos332.Orbit.period_bound
#print axioms Erdos332.Orbit.hosts.opposite
#print axioms Erdos332.Orbit.universal_cycle
#print axioms Erdos332.Orbit.hit.reflect
#print axioms Erdos332.Orbit.hit.finite
#print axioms Erdos332.Orbit.half_circle
#print axioms Erdos332.Orbit.covers.every
#print axioms Erdos332.Orbit.universal.equates
#print axioms Erdos332.Orbit.eventually_core
#print axioms Erdos332.Orbit.internal
#print axioms Erdos332.Orbit.core_connected
#print axioms Erdos332.Orbit.word_path
#print axioms Erdos332.Orbit.unpack
#print axioms Erdos332.Orbit.exact_dictionary
#print axioms Erdos332.Orbit.word_bound
#print axioms Erdos332.Orbit.core_demand
#print axioms Erdos332.Orbit.extract
#print axioms Erdos332.Orbit.feasible.of_width
#print axioms Erdos332.Orbit.late_pair
#print axioms Erdos332.Orbit.pigeon
#print axioms Erdos332.Orbit.unsigned
#print axioms Erdos332.Orbit.of_cofinal
#print axioms Erdos332.Orbit.circle_loop
#print axioms Erdos332.Orbit.circle_at
#print axioms Erdos332.Orbit.overlap_iff
#print axioms Erdos332.Orbit.test_iff
#print axioms Erdos332.Orbit.legal.trans
#print axioms Erdos332.Orbit.legal.shrink
#print axioms Erdos332.Orbit.periodic_width
#print axioms Erdos332.Orbit.remove_cap
#print axioms Erdos332.Orbit.test.shrink
#print axioms Erdos332.Orbit.test.widen
#print axioms Erdos332.Orbit.sharp
#print axioms Erdos332.erdos_332
#print axioms Erdos332.erdos_332.converse
#print axioms Erdos332.erdos_332.sharp
#print axioms Erdos332.Orbit.graph_test
#print axioms Erdos332.Orbit.graph_iff
#print axioms Erdos332.Orbit.propagate
#print axioms Erdos332.Orbit.finite_scan
#print axioms Erdos332.Orbit.loop_width
#print axioms Erdos332.Orbit.frame_on
#print axioms Erdos332.Orbit.glides
#print axioms Erdos332.Orbit.erase_frame
#print axioms Erdos332.Orbit.add_frame
#print axioms Erdos332.Orbit.glide_connected
#print axioms Erdos332.Orbit.glide_demand
#print axioms Erdos332.Orbit.two_marks
#print axioms Erdos332.Orbit.island_language
#print axioms Erdos332.Orbit.island_models
#print axioms Erdos332.Orbit.clear_islands
#print axioms Erdos332.Orbit.island_width
#print axioms Erdos332.Orbit.schedule_visits
#print axioms Erdos332.Orbit.site_gap
#print axioms Erdos332.Orbit.sparse_circles
#print axioms Erdos332.Orbit.worked
#print axioms Erdos332.Orbit.all_lags
#print axioms Erdos332.Orbit.rows
#print axioms Erdos332.Orbit.paper
#print axioms Erdos332.Orbit.extremal
#print axioms Erdos332.Orbit.factor_transfer
