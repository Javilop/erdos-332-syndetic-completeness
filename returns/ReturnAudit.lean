import ReturnAnswer

/-! Independent statements of the sample, shrinking events, pass
threshold and conclusions. These checks do not use automation. -/
namespace Erdos332
open Returns Interlock Set Filter Topology
set_option autoImplicit false

example (q : ℕ → ℕ) (u : ℕ → ℝ) :
    (Clock q ∧ Radii u) ↔
      (StrictMono q ∧ ∀ d : ℕ, ∀ᶠ j in atTop, q j + d < q (j+1)) ∧
        (∀ j, 0 < u j) ∧ Antitone u ∧ Tendsto u atTop (𝓝 0) := Iff.rfl

example (y z w : ℝ) :
    Near y z w ↔ ∃ k : ℤ, |y - k - z| < w := Iff.rfl

example (q : ℕ → ℕ) (u : ℕ → ℝ) (a b : ℝ) (h n : ℕ) :
    n ∈ Sample q u a b h ↔
      (∃ j, (Near (a*q j) 0 (u j) ∧ Near (a*(q j:ℝ)^2) 0 (u j)) ∧
        (n=q j ∨ n=q j+h)) ∨
      q 0 ≤ n ∧ (∀ j, q j ≤ n → Near (b*n) 0 (u j)) ∧
        Near (a*(n:ℝ)^2) (1/2) (1/16) := Iff.rfl

example (q : ℕ → ℕ) (u : ℕ → ℝ) (a b : ℝ) :
    Joint q u a b ↔
      ∀ d : ℤ, ∀ N : ℕ, ∃ j ≥ N, Primary q u a j ∧
        ∃ t : ℕ, (t:ℤ)-q j=d ∧ Near (b*t) 0 (u j) := Iff.rfl

example (q : ℕ → ℕ) (u : ℕ → ℝ) (a b : ℝ) :
    Rare q u a b ↔
      ∀ d : ℤ, ∀ᶠ j in atTop, Primary q u a (j+1) →
        ∀ t : ℕ, (t:ℤ)-q (j+1)=d → ¬Near (b*t) 0 (u j) := Iff.rfl

example (q : ℕ → ℕ) (u : ℕ → ℝ) (a b : ℝ) (h : ℕ) :
    (∀ z : ℝ, ∀ N : ℕ, ∃ j ≥ N, Primary q u a j ∧ Near (b*q j) z (u j)) →
    Clock q → Radii u → (1/500 ≤ a ∧ a ≤ 1/499) → 24 ≤ h →
    erdos_332.answer (Sample q u a b h) ∧ Width (Sample q u a b h) h ∧
    HasBoundedGaps (D_A (Sample q u a b h)) := @direct_test q u a b h

example (q : ℕ → ℕ) (u : ℕ → ℝ) :
    Clock q → Radii u →
    Dense (Typical q u) ∧ IsGδ (Typical q u) ∧
    ∀ p ∈ Typical q u, (1/500 ≤ p.1 ∧ p.1 ≤ 1/499) →
      (∀ h : ℕ, Three (Sample q u p.1 p.2 h) ∧
        Width (Sample q u p.1 p.2 h) 47 ∧
        HasBoundedGaps (D_A (Sample q u p.1 p.2 h)) ∧
        (erdos_332.answer (Sample q u p.1 p.2 h) ↔ 24 ≤ h) ∧
        (∀ C : ℕ, 0 < C → (Grow (Sample q u p.1 p.2 h) C ↔ 24 ≤ h ∧ h ≤ C)) ∧
        (24 ≤ h → Width (Sample q u p.1 p.2 h) h)) ∧
      (∀ w : ℕ, Width (Sample q u p.1 p.2 0) w ↔ 47 ≤ w) := @family q u

example (q : ℕ → ℕ) (u : ℕ → ℝ) (a b : ℝ) :
    Rare q u a b → Clock q → Radii u → Aperiodic b →
      ∀ h : ℕ, ¬ HasBoundedGaps (D_A (Sample q u a b h)) := @Rare.obstruct q u a b

example (q : ℕ → ℕ) (u : ℕ → ℝ) (a b : ℝ) :
    Joint q u a b → Clock q → Radii u → Band a → Irrational a → Irrational b →
      ∀ h : ℕ, ∀ d : ℤ, d ∈ D_A (Sample q u a b h) ↔ d=0 ∨ d=h ∨ d= -(h:ℤ) ∨
        d ∈ Arc a ∨ d+h ∈ Arc a ∨ d-h ∈ Arc a := @Joint.spectrum q u a b

example (a : ℝ) : Irrational a → ∀ N : ℕ, ∃ n ≥ N, ∃ p q : ℤ,
    Slab (a*(n:ℝ)^2-p) 992605 992625 ∧ Slab (2*a*n-q) 191836 191856 := @visits a

example (a : ℝ) : Band a → ∀ z : ℤ, ∃ d ∈ Arc a, z ≤ d ∧ d < z+47 :=
  @forty_seven a

example (S T : Set ℕ) :
    Far S → Far T → ∀ h : ℕ, Test (Overlay S T h) ↔
      ∀ᶠ r : ℕ in atTop, ∀ N, ∃ p ∈ S, ∃ t ∈ T, N ≤ p ∧ N ≤ t ∧
        ((p+r < t ∧ t ≤ p+r+h) ∨ (p ≤ t+r ∧ t+r < p+h)) := @two_channel_iff S T

end Erdos332

#print axioms Erdos332.Returns.singleton_pair
#print axioms Erdos332.Returns.advance
#print axioms Erdos332.Returns.crossing
#print axioms Erdos332.Returns.flatten
#print axioms Erdos332.Returns.trace
#print axioms Erdos332.Returns.phase
#print axioms Erdos332.Returns.Sweeps.coupled
#print axioms Erdos332.Returns.transfer
#print axioms Erdos332.Returns.places
#print axioms Erdos332.Returns.grow
#print axioms Erdos332.Returns.sweep_passes
#print axioms Erdos332.Returns.away
#print axioms Erdos332.Returns.apart
#print axioms Erdos332.Returns.regular_far
#print axioms Erdos332.Returns.clock_far
#print axioms Erdos332.Returns.Far.local
#print axioms Erdos332.Returns.pp
#print axioms Erdos332.Returns.mesh_raise
#print axioms Erdos332.Returns.Channel.step
#print axioms Erdos332.Returns.initial
#print axioms Erdos332.Returns.OpenCuts.test
#print axioms Erdos332.Returns.Far.at_scale
#print axioms Erdos332.Returns.trapped
#print axioms Erdos332.Returns.fences
#print axioms Erdos332.Returns.force_channel
#print axioms Erdos332.Returns.cuts
#print axioms Erdos332.Returns.two_channel_iff
#print axioms Erdos332.Returns.lone
#print axioms Erdos332.Returns.no_short
#print axioms Erdos332.Returns.budget
#print axioms Erdos332.Returns.Across.flip
#print axioms Erdos332.Returns.Across.left
#print axioms Erdos332.Returns.Across.right
#print axioms Erdos332.Returns.Across.zero
#print axioms Erdos332.Returns.Across.inside
#print axioms Erdos332.Returns.overlay_union
#print axioms Erdos332.Returns.pair_only
#print axioms Erdos332.Returns.support
#print axioms Erdos332.Returns.no_cross
#print axioms Erdos332.Returns.isolated
#print axioms Erdos332.Returns.sample_eq
#print axioms Erdos332.Returns.slow_far
#print axioms Erdos332.Returns.hit_phase
#print axioms Erdos332.Returns.allowed
#print axioms Erdos332.Returns.shape
#print axioms Erdos332.Returns.no_delay
#print axioms Erdos332.Returns.finite_choice
#print axioms Erdos332.Returns.delay_iff
#print axioms Erdos332.Returns.reflected
#print axioms Erdos332.Returns.arc_mem
#print axioms Erdos332.Returns.take_gate
#print axioms Erdos332.Returns.Joint.accept
#print axioms Erdos332.Returns.Joint.profile
#print axioms Erdos332.Returns.Rare.obstruct
#print axioms Erdos332.Returns.Joint.all_delays
#print axioms Erdos332.Returns.near_open
#print axioms Erdos332.Returns.grid
#print axioms Erdos332.Returns.stage_open
#print axioms Erdos332.Returns.exact_near
#print axioms Erdos332.Returns.stage_dense
#print axioms Erdos332.Returns.typical
#print axioms Erdos332.Returns.frequent
#print axioms Erdos332.Returns.cap_bound
#print axioms Erdos332.Returns.dom_bound
#print axioms Erdos332.Returns.inequality
#print axioms Erdos332.Returns.impossible
#print axioms Erdos332.Returns.checked
#print axioms Erdos332.Returns.Excludes.glue
#print axioms Erdos332.Returns.upper_checked
#print axioms Erdos332.Returns.miss_check
#print axioms Erdos332.Returns.lower_checked
#print axioms Erdos332.Returns.lower_box
#print axioms Erdos332.Returns.avoid_midpoint
#print axioms Erdos332.Returns.enters
#print axioms Erdos332.Returns.signed_slope
#print axioms Erdos332.Returns.forty_seven
#print axioms Erdos332.Returns.forty_six
#print axioms Erdos332.Returns.delay_cutoff
#print axioms Erdos332.Returns.Across.embed
#print axioms Erdos332.Returns.spectrum
#print axioms Erdos332.Returns.Profile.width
#print axioms Erdos332.Returns.Profile.sharp
#print axioms Erdos332.Returns.Sweeps.joint
#print axioms Erdos332.Returns.Joint.direct
#print axioms Erdos332.Returns.direct_test
#print axioms Erdos332.Returns.Shear.shift_pos
#print axioms Erdos332.Returns.Shear.shift_slope
#print axioms Erdos332.Returns.Shear.add
#print axioms Erdos332.Returns.Shear.lift
#print axioms Erdos332.Returns.Shear.tor_int
#print axioms Erdos332.Returns.Shear.tor_shift
#print axioms Erdos332.Returns.Shear.residue_step
#print axioms Erdos332.Returns.Shear.mesh
#print axioms Erdos332.Returns.Shear.grid_hit
#print axioms Erdos332.Returns.peel
#print axioms Erdos332.Returns.visits
#print axioms Erdos332.Returns.no_edge
#print axioms Erdos332.Returns.aperiodic
#print axioms Erdos332.Returns.three
#print axioms Erdos332.Returns.Joint.decision
#print axioms Erdos332.Returns.Joint.spectrum
#print axioms Erdos332.Returns.family
