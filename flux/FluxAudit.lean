import Obstruction
import Score

/-! Independent statement checks. These use only definitional reduction
and fully applied theorem constants. -/
namespace Erdos332
open MeasureTheory Set Filter Topology Flux Flux.Law
open scoped Classical
set_option autoImplicit false
noncomputable section

example (A : Set ℕ) :
    erdos_332.answer A → HasBoundedGaps (D_A A) := erdos_332 A

example (A : Set ℕ) :
    erdos_332.answer A ↔ ∃ L m, 0 < L ∧ 0 < m ∧ ∀ s < L, ∀ k : ℕ,
      ∃ N H b, Stage ((Finset.Iic N).filter (· ∈ A)) L m s k H b := Iff.rfl

example (S : Finset ℕ) (u : ℕ) :
    components S u =
      let V := S.biUnion fun i => Finset.Icc (2*i) (2*(i+u))
      (V.filter (fun t => t+1 ∉ V)).card := rfl

example (S : Finset ℕ) (L m s k H b : ℕ) :
    Stage S L m s k H b ↔
      let x := fun i : ℕ => components S (s+i*L)-components S (s+(i+1)*L)
      let y := fun i => min b (x i)
      let T := ∑ i ∈ Finset.range H, y i
      let E := ∑ i ∈ Finset.range H, (y i)^2
      k+m ≤ H ∧ (∀ i < H, x i ≤ (L+2*m)*b) ∧ (H-m)*E+2*k*m*T < T^2 := Iff.rfl

example (N b : ℕ → ℕ) (A : Set ℕ) :
    Schedule.erdos_332.answer N b A ↔ ∃ L m : ℕ, 0 < L ∧ 0 < m ∧
      ∀ᶠ k in atTop, ∀ s < L, Stage (marks A (N k)) L m s k (k+m) (b k) := Iff.rfl

example (N b : ℕ → ℕ) (A : Set ℕ) :
    Schedule.erdos_332.answer N b A → HasBoundedGaps (D_A A) := Schedule.erdos_332 N b A

example (A X : Set ℕ) (u : ℕ) :
    flips A X u = ((Finset.range u).filter fun j => ¬(j ∈ A ↔ j ∈ X)).card := rfl

example (q : ℕ → ℕ) (r : ℕ → ℝ) (a c : ℝ) (n : ℕ) :
    n ∈ data q r a c ↔
      (∃ i, n=q i ∧ (∃ v : ℤ, |a*n-v| < r i) ∧ (∃ w : ℤ, |a*(n:ℝ)^2-w| < r i)) ∨
      ((∃ i, q i ≤ n ∧ n < q (i+1) ∧ ∃ v : ℤ, |c*n-v| < r i) ∧
        ∃ w : ℤ, 7/16 < a*(n:ℝ)^2-w ∧ a*(n:ℝ)^2-w < 9/16) := Iff.rfl

example (q : ℕ → ℕ) (r : ℕ → ℝ) :
    2 ≤ q 0 → (∀ i, (q i)^3 ≤ q (i+1)) →
    (∀ i, 0 < r i) → Antitone r → Tendsto r atTop (𝓝 0) →
    Tendsto (fun u => ∑ i ∈ Finset.range u, (r i)^3) atTop atTop →
    ∃ N b : ℕ → ℕ, ∀ᵐ z ∂(volume.restrict (Ioc (0:ℝ) 1)).prod
      (volume.restrict (Ioc (0:ℝ) 1)), 1/500 ≤ z.1 → z.1 ≤ 1/499 →
      let X := data q r z.1 z.2
      (Scheduled N b X 47 1 ∧ Width X 47) ∧
      (∃ Y ⊆ X, D_A Y = D_A X ∧ ¬ Answer N b Y) ∧
      ∀ m : ℕ, 0 < m → ∀ K : ℝ, 0 ≤ K → K < 16*m → ∀ A : Set ℕ,
        (∀ R : ℝ, K < R → ∀ᶠ J in atTop,
          (flips A X (q J) : ℝ) ≤ R * ∑ i ∈ Finset.range J, (r i)^3) →
        Scheduled N b A 47 m ∧ Answer N b A ∧
          HasBoundedGaps (D_A A) ∧ Width A (m*47) := Schedule.apply_plan q r

example (A : Set ℕ) (w : ℕ) :
    Width A w ↔ ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+(w:ℤ) := Iff.rfl

example (q : ℕ → ℕ) (r : ℕ → ℝ) (L : ℕ) :
    Cubic q → Returns.Radii r → Diverges r → 0 < L → (∀ i, L ∣ q i) →
    ∀ᵐ a ∂law, ∀ᵐ c ∂law, ∀ K : ℝ, 0 ≤ K →
      Best q (source q (Slow q r a) (multiples L) r c) L (scale r) K (⌊K/16⌋₊+1) :=
  @optimal_series q r L

example (q : ℕ → ℕ) (X : Set ℕ) (L : ℕ) (v : ℕ → ℝ) (K : ℝ) (m : ℕ) :
    Best q X L v K m ↔
      (∀ A : Set ℕ, Allow q X A v K → Test A L m ∧ Width A (m*L)) ∧
      ∃ A ⊆ X, Allow q X A v K ∧ ∀ w < m*L, ¬Width A w := Iff.rfl

example (q : ℕ → ℕ) (r : ℕ → ℝ) :
    Cubic q → Returns.Radii r → Diverges r →
    ∃ N b : ℕ → ℕ, ∀ᵐ a ∂law, Returns.Band a → ∀ᵐ c ∂law,
      let X := data q r a c
      Protect q N b X (scale r) ∧
      ∀ F : Finset ℕ, ∃ A ⊆ X, Allow q X A (scale r) (16*F.card) ∧
        Scheduled N b A 47 (F.card+1) ∧ Width A ((F.card+1)*47) ∧
        ∀ s ∈ F, ((s:ℤ)+1) ∉ D_A A := @Schedule.moving_holes q r

example (q : ℕ → ℕ) (X : Set ℕ) (v : ℕ → ℝ) (w : ℕ → Bool) :
    w ∈ Barrier.tapes q X v ↔ (∀ j, w j = true → j ∈ X) ∧
      ∀ j, (damage q X (tape w) j:ℝ) ≤ 24*v j := Iff.rfl

example (q : ℕ → ℕ) (X : Set ℕ) (v : ℕ → ℝ) :
    Barrier.Uncovered q X v ↔
      ∀ C : ℕ → Set (Barrier.tapes q X v), (∀ i, IsClosed (C i)) →
      (∀ i, ∃ d : ℕ, ∀ w ∈ C i, ((d:ℤ)+1) ∈ D_A (tape w.val)) →
      ∃ w, ∀ i, w ∉ C i := Iff.rfl

example (q : ℕ → ℕ) (r : ℕ → ℝ) :
    Cubic q → Returns.Radii r → Diverges r →
    ∃ N b : ℕ → ℕ, ∀ᵐ a ∂law, Returns.Band a → ∀ᵐ c ∂law,
      let X := data q r a c
      IsCompact (Barrier.tapes q X (scale r)) ∧ (Barrier.tapes q X (scale r)).Nonempty ∧
      (∀ w ∈ Barrier.tapes q X (scale r), Scheduled N b (tape w) 47 2 ∧ Width (tape w) 94) ∧
      Barrier.Uncovered q X (scale r) := @Barrier.obstruction q r

example (x : ℕ → ℕ) (C H m k : ℕ) :
    Score.Good x C H m k ↔
      let level := ((Finset.range H).sup x + C - 1) / C
      let z := fun j => min level (x j)
      let total := ∑ j ∈ Finset.range H, z j
      let squares := ∑ j ∈ Finset.range H, (z j)^2
      C*(H-m)*squares + 2*k*m*total < C*total^2 := Iff.rfl

example (N : ℕ → ℕ) (A : Set ℕ) (L m : ℕ) :
    Score.Fixed N A L m ↔
    0 < L ∧ 0 < m ∧ ∀ᶠ n in atTop, ∀ t < L,
      Score.Good (profile (marks A (N n)) t L) (L+2*m) (n+m) m n := Iff.rfl

example (A : Set ℕ) (L m : ℕ) :
    Score.Free A L m ↔ Test A L m := Score.equivalent

example (N : ℕ → ℕ) (A : Set ℕ) :
    Score.Proposed N A → HasBoundedGaps (D_A A) := Score.sufficient N A

end
end Erdos332

#print axioms Erdos332.Returns.away
#print axioms Erdos332.Returns.clock_far
#print axioms Erdos332.Returns.cap_bound
#print axioms Erdos332.Returns.dom_bound
#print axioms Erdos332.Returns.inequality
#print axioms Erdos332.Returns.impossible
#print axioms Erdos332.Returns.checked
#print axioms Erdos332.Returns.Excludes.glue
#print axioms Erdos332.Returns.upper_checked
#print axioms Erdos332.Returns.avoid_midpoint
#print axioms Erdos332.Returns.enters
#print axioms Erdos332.Returns.signed_slope
#print axioms Erdos332.Returns.forty_seven
#print axioms Erdos332.Flux.cauchy
#print axioms Erdos332.Flux.Dispersed.large
#print axioms Erdos332.Flux.sufficient_mass
#print axioms Erdos332.Flux.clip_mass
#print axioms Erdos332.Flux.of_shortfall
#print axioms Erdos332.Flux.in_paint
#print axioms Erdos332.Flux.in_ends
#print axioms Erdos332.Flux.boundary_eq
#print axioms Erdos332.Flux.components_eq
#print axioms Erdos332.Flux.ends_anti
#print axioms Erdos332.Flux.count
#print axioms Erdos332.Flux.lost
#print axioms Erdos332.Flux.different
#print axioms Erdos332.Flux.pair
#print axioms Erdos332.Flux.mem_marks
#print axioms Erdos332.Flux.Stage.many
#print axioms Erdos332.Flux.Stage.block
#print axioms Erdos332.Flux.Test.positive
#print axioms Erdos332.Flux.Test.windows
#print axioms Erdos332.Flux.Test.width
#print axioms Erdos332.Flux.Pass.sufficient
#print axioms Erdos332.Flux.changed
#print axioms Erdos332.Flux.charges
#print axioms Erdos332.Flux.lost_sum
#print axioms Erdos332.Flux.any_change
#print axioms Erdos332.Flux.sparse_change
#print axioms Erdos332.Flux.growth
#print axioms Erdos332.Flux.transfer
#print axioms Erdos332.Flux.robustness
#print axioms Erdos332.Flux.Law.Good.on
#print axioms Erdos332.Flux.Law.Good.const
#print axioms Erdos332.Flux.Law.Good.add
#print axioms Erdos332.Flux.Law.Good.sub
#print axioms Erdos332.Flux.Law.Good.mul
#print axioms Erdos332.Flux.Law.Good.square
#print axioms Erdos332.Flux.Law.Good.additive
#print axioms Erdos332.Flux.Law.Good.dev
#print axioms Erdos332.Flux.Law.centered
#print axioms Erdos332.Flux.Law.low_period
#print axioms Erdos332.Flux.Law.Unit.mul
#print axioms Erdos332.Flux.Law.Unit.mean
#print axioms Erdos332.Flux.Law.Unit.bounded
#print axioms Erdos332.Flux.Law.Unit.cancel
#print axioms Erdos332.Flux.Law.pulse_measurable
#print axioms Erdos332.Flux.Law.pulse_range
#print axioms Erdos332.Flux.Law.pulse_unit
#print axioms Erdos332.Flux.Law.gate_unit
#print axioms Erdos332.Flux.Law.pulse_period
#print axioms Erdos332.Flux.Law.gate_period
#print axioms Erdos332.Flux.Law.gate_cut
#print axioms Erdos332.Flux.Law.pulse_interval
#print axioms Erdos332.Flux.Law.pulse_mean
#print axioms Erdos332.Flux.Law.gate_mean
#print axioms Erdos332.Flux.Law.slice_bound
#print axioms Erdos332.Flux.Law.in_part
#print axioms Erdos332.Flux.Law.split_gate
#print axioms Erdos332.Flux.Law.Flat.gate_mul
#print axioms Erdos332.Flux.Law.Flat.pos
#print axioms Erdos332.Flux.Law.gate_signal
#print axioms Erdos332.Flux.Law.double_period
#print axioms Erdos332.Flux.Law.double_unit
#print axioms Erdos332.Flux.Law.double_signal
#print axioms Erdos332.Flux.Law.double_mean
#print axioms Erdos332.Flux.Law.Signal.scale
#print axioms Erdos332.Flux.Law.Good.avg_add
#print axioms Erdos332.Flux.Law.Good.avg_sub
#print axioms Erdos332.Flux.Law.cov_dev
#print axioms Erdos332.Flux.Law.cov_le
#print axioms Erdos332.Flux.Law.Signal.cov_le
#print axioms Erdos332.Flux.Law.residual_sum
#print axioms Erdos332.Flux.Law.residual_good
#print axioms Erdos332.Flux.Law.spread_next
#print axioms Erdos332.Flux.Law.Cubic.min
#print axioms Erdos332.Flux.Law.Cubic.twice
#print axioms Erdos332.Flux.Law.Cubic.mono
#print axioms Erdos332.Flux.Law.Cubic.clock
#print axioms Erdos332.Flux.Law.Cubic.geo
#print axioms Erdos332.Flux.Law.Cubic.inverse
#print axioms Erdos332.Flux.Law.Cubic.over
#print axioms Erdos332.Flux.Law.Cubic.row
#print axioms Erdos332.Flux.Law.Cubic.spread_bound
#print axioms Erdos332.Flux.Law.ae_sum
#print axioms Erdos332.Flux.Law.Fast.ae
#print axioms Erdos332.Flux.Law.checkpoints
#print axioms Erdos332.Flux.Law.Fast.negligible
#print axioms Erdos332.Flux.Law.primary_value
#print axioms Erdos332.Flux.Law.primary_error
#print axioms Erdos332.Flux.Law.primary_law
#print axioms Erdos332.Flux.Law.mem_hits
#print axioms Erdos332.Flux.Law.detector_value
#print axioms Erdos332.Flux.Law.detector_mean
#print axioms Erdos332.Flux.Law.prev_weight
#print axioms Erdos332.Flux.Law.Rate.backward
#print axioms Erdos332.Flux.Law.sample_law
#print axioms Erdos332.Flux.Law.generic
#print axioms Erdos332.Flux.Law.ordinary_far
#print axioms Erdos332.Flux.Law.Alone.identical
#print axioms Erdos332.Flux.Law.solitary
#print axioms Erdos332.Flux.Law.few
#print axioms Erdos332.Flux.Law.sparse
#print axioms Erdos332.Flux.Law.mem_links
#print axioms Erdos332.Flux.Law.near_loss
#print axioms Erdos332.Flux.Law.lower_links
#print axioms Erdos332.Flux.Law.upper_links
#print axioms Erdos332.Flux.Law.clamp_limits
#print axioms Erdos332.Flux.Law.clamp_fixed
#print axioms Erdos332.Flux.Law.carrier.select
#print axioms Erdos332.Flux.Law.found
#print axioms Erdos332.Flux.Law.Guide.lower
#print axioms Erdos332.Flux.Law.upper_links_count
#print axioms Erdos332.Flux.Law.pilots_far
#print axioms Erdos332.Flux.Law.bracket
#print axioms Erdos332.Flux.Law.fit_law
#print axioms Erdos332.Flux.Law.upper_total
#print axioms Erdos332.Flux.Law.balance
#print axioms Erdos332.Flux.Law.room
#print axioms Erdos332.Flux.Law.floor_budget
#print axioms Erdos332.Flux.Law.Balanced.edited
#print axioms Erdos332.Flux.Law.robust_law
#print axioms Erdos332.Flux.Law.weight_law
#print axioms Erdos332.Flux.Law.cube_law
#print axioms Erdos332.Flux.Law.carrier47
#print axioms Erdos332.Flux.Law.zero_delay
#print axioms Erdos332.Flux.Law.bounded_orbit
#print axioms Erdos332.Flux.Law.shift
#print axioms Erdos332.Flux.Law.skip_clock
#print axioms Erdos332.Flux.Law.skip_radii
#print axioms Erdos332.Flux.Law.skip_inf
#print axioms Erdos332.Flux.Law.tail_source
#print axioms Erdos332.Flux.Law.damage_tail
#print axioms Erdos332.Flux.Law.robust_tail
#print axioms Erdos332.Flux.Law.all_weights
#print axioms Erdos332.Flux.Law.every_series
#print axioms Erdos332.Flux.Law.undelayed
#print axioms Erdos332.Flux.Law.Robust.base
#print axioms Erdos332.Flux.Law.divergent_pass
#print axioms Erdos332.Flux.Law.univ_fails
#print axioms Erdos332.Flux.Law.universal_D
#print axioms Erdos332.Flux.Law.law_exists
#print axioms Erdos332.Flux.Law.same_D
#print axioms Erdos332.Flux.Law.far_fails
#print axioms Erdos332.Flux.Law.diagonal
#print axioms Erdos332.Flux.Law.envelope_iff
#print axioms Erdos332.Flux.Law.fixed_prop
#print axioms Erdos332.Flux.Law.gate_event
#print axioms Erdos332.Flux.Law.orbit_event
#print axioms Erdos332.Flux.Law.word_event
#print axioms Erdos332.Flux.Law.envelope_event
#print axioms Erdos332.Flux.Law.band_event
#print axioms Erdos332.Flux.Law.conditional_event
#print axioms Erdos332.Flux.Law.both_bounded
#print axioms Erdos332.Flux.Law.joint
#print axioms Erdos332.Flux.Law.epoch
#print axioms Erdos332.Flux.Law.data_eq
#print axioms Erdos332.Flux.Law.damage_eq
#print axioms Erdos332.erdos_332
#print axioms Erdos332.flux_application
#print axioms Erdos332.positive_rectangle
#print axioms Erdos332.Flux.Law.level_pos
#print axioms Erdos332.Flux.Law.level_mono
#print axioms Erdos332.Flux.Law.level_inf
#print axioms Erdos332.Flux.Law.level_sum
#print axioms Erdos332.Flux.Law.Gauge.grid
#print axioms Erdos332.Flux.Law.stretch
#print axioms Erdos332.Flux.Law.Grid.fill
#print axioms Erdos332.Flux.Law.scale_gauge
#print axioms Erdos332.Flux.Law.cut_sub
#print axioms Erdos332.Flux.Law.cut_misses
#print axioms Erdos332.Flux.Law.cut_cost
#print axioms Erdos332.Flux.Law.target_bound
#print axioms Erdos332.Flux.Law.tally_mono
#print axioms Erdos332.Flux.Law.finite_tally
#print axioms Erdos332.Flux.Law.tally_upper
#print axioms Erdos332.Flux.Law.Robust.allowed
#print axioms Erdos332.Flux.Law.erase_all
#print axioms Erdos332.Flux.Law.CanRemove.shift
#print axioms Erdos332.Flux.Law.erase_cube
#print axioms Erdos332.Flux.Law.erase_series
#print axioms Erdos332.Flux.Law.CanRemove.no_common
#print axioms Erdos332.Flux.Law.blind
#print axioms Erdos332.Flux.Law.multiple_carrier
#print axioms Erdos332.Flux.Law.multiple_source
#print axioms Erdos332.Flux.Law.puncture
#print axioms Erdos332.Flux.Law.CanRemove.hole
#print axioms Erdos332.Flux.Law.best
#print axioms Erdos332.Flux.Law.optimal_series
#print axioms Erdos332.Flux.Law.small_batch
#print axioms Erdos332.Flux.Law.batch_cover
#print axioms Erdos332.Flux.Law.budget_root
#print axioms Erdos332.Flux.Law.thinning
#print axioms Erdos332.Flux.Law.contrast
#print axioms Erdos332.Flux.Law.Scheduled.test
#print axioms Erdos332.Flux.Law.Answer.sufficient
#print axioms Erdos332.Flux.Law.late
#print axioms Erdos332.Flux.Law.Screen.stage
#print axioms Erdos332.Flux.Law.err_pos
#print axioms Erdos332.Flux.Law.lower_pos
#print axioms Erdos332.Flux.Law.quota_inf
#print axioms Erdos332.Flux.Law.standard_screen
#print axioms Erdos332.Flux.Law.finite_law
#print axioms Erdos332.Flux.Law.reject_event
#print axioms Erdos332.Flux.Law.no_reject
#print axioms Erdos332.Flux.Law.calendar_exists
#print axioms Erdos332.Flux.Law.Calendar.success
#print axioms Erdos332.Flux.Law.Calendar.protects
#print axioms Erdos332.Flux.Law.Protect.shift
#print axioms Erdos332.Flux.Law.fixed_plan
#print axioms Erdos332.Flux.Law.finite_closed
#print axioms Erdos332.Flux.Law.cell_closed
#print axioms Erdos332.Flux.Law.f_sigma
#print axioms Erdos332.Flux.Law.over_stage
#print axioms Erdos332.Flux.Law.subword
#print axioms Erdos332.Schedule.erdos_332
#print axioms Erdos332.Schedule.apply_plan
#print axioms Erdos332.Schedule.moving_holes
#print axioms Erdos332.Barrier.read_back
#print axioms Erdos332.Barrier.tapes_closed
#print axioms Erdos332.Barrier.starts
#print axioms Erdos332.Barrier.pass
#print axioms Erdos332.Barrier.early
#print axioms Erdos332.Barrier.late_cost
#print axioms Erdos332.Barrier.extension
#print axioms Erdos332.Barrier.can_avoid
#print axioms Erdos332.Barrier.no_cover
#print axioms Erdos332.Barrier.obstruction
#print axioms Erdos332.Flux.Score.flatten
#print axioms Erdos332.Flux.Score.cap_le
#print axioms Erdos332.Flux.Score.clip_bound
#print axioms Erdos332.Flux.Score.condense
#print axioms Erdos332.Flux.Score.good
#print axioms Erdos332.Flux.Score.from_stage
#print axioms Erdos332.Flux.Score.to_stage
#print axioms Erdos332.Flux.Score.equivalent
#print axioms Erdos332.Flux.Score.of_schedule
#print axioms Erdos332.Flux.Score.width
#print axioms Erdos332.Flux.Score.sufficient
#print axioms Erdos332.Flux.Score.cell_closed
#print axioms Erdos332.Flux.Score.f_sigma
#print axioms Erdos332.Flux.Score.subword
#print axioms Erdos332.Flux.Score.apply_plan
