import MixPeriod
import MixStable

/-! Independent statements of the classification, the graph certificate, the width formula,
the octal separation and a sufficient condition for arbitrary subsets of the naturals. -/
namespace Erdos332
open DigitUnion Orbit Radix
open scoped Classical
set_option autoImplicit false
variable {ι : Type} [Fintype ι]

example (f : Family ι) (ht : ∀ i, ∀ N, ∃ t ≥ N, f.base t - 1 ∉ f.digit i t) :
    (∃ m : ℕ, m > 0 ∧ ∀ z : ℤ, ∃ d ∈ {d : ℤ | Set.Infinite {t : ℕ × ℕ |
      t.1 ∈ f.numbers ∧ t.2 ∈ f.numbers ∧ (t.1 : ℤ) - t.2 = d}},
      z ≤ d ∧ d < z + (m : ℤ)) ↔
    ∃ i j, (∀ N, ∃ n ≥ N, ∃ e, 0 < e ∧ e ∈ f.digit i n ∧ e ∈ f.digit j n) ∧
      ∃ r, ∀ n ≥ r, ∀ z : ℤ, ∃ x ∈ f.digit i n, ∃ y ∈ f.digit j n,
        ∃ c : ℤ, z = (x:ℤ)-y+f.base n*c := f.decide_union ht

example (s : ℕ → Level ι) (x : ℕ) :
    x ∈ (build s).numbers ↔ ∃ i, ∀ n, (x/(build s).P n)%(s n).b ∈ (s n).E i :=
  by_digits s x

example (s : ℕ → Level ι) (r p : ℕ) (hp : 0 < p) (h : cycleSignals s r p) :
    finiteTest s r p = true ↔ (∀ i, (build s).thin i) ∧
      HasBoundedGaps (D_A (build s).numbers) := cycle_test s r p hp h

variable (f : Family ι) (ht : ∀ i, f.thin i)
include ht in
example (z : ℤ) :
    z ∈ D_A f.numbers ↔ ∃ i j, f.live i j ∧ ∃ x ∈ (f.part i).cantor,
      ∃ y ∈ (f.part j).cantor, (x:ℤ)-y=z := f.decomposition ht z

include ht in
example (i j : ι) (r h : ℕ) (hi : f.live i j) (hc : From (f.coversAt i j) r) :
    test (bit f.numbers) h (f.P r) := f.scale ht hi hc h

include ht in
example (i j : ι) (r : ℕ) (hi : f.live i j) (hc : From (f.coversAt i j) r) (z : ℤ) :
    (f.P r : ℤ)*z ∈ D_A f.numbers := f.subgroup ht hi hc z

include ht in
example (h : ¬ f.passes) (m : ℕ) :
    ∃ r k : ℕ, ∀ e : ℕ, e ≤ m → ∀ q : ℤ,
      (k:ℤ)+e+f.P r*q ∉ D_A f.numbers := f.repeated_holes ht h m

include ht in
example (m : ℕ) :
    width f.numbers m ↔ ∀ n, f.prefixWidth m n := f.exact_width ht m

example (A : Set ℕ) (B R : ℕ)
    (h : ∀ H : ℕ, ∃ (g : Family Bool) (r n u : ℕ), r ≤ n ∧ g.P r ≤ B ∧
      (∀ t, r ≤ t → t < n → g.coversAt false true t) ∧ g.margin true H n ∧
      g.common false true n ∧ (∀ i, ∀ x ∈ (g.part i).tile (n+1),
        ∃ a ∈ A, u+x ≤ a ∧ a ≤ u+x+R)) :
    width A (B+2*R) := moving_width h

open DigitUnion.Octal

example (w : ℕ → Bool) (z : ℤ) :
    ∃ x ∈ (pair w).numbers, ∃ y ∈ (pair w).numbers, (x:ℤ)-y=z :=
  ordinary w z

example (w v : ℕ → Bool) (i : Bool) (z : ℤ) :
    (pair w).diff i i z ↔ (pair v).diff i i z := same_pure w v i z

example (w : ℕ → Bool) :
    HasBoundedGaps (D_A (pair w).numbers) ↔ (∀ N, ∃ n ≥ N, w n=true) :=
  dichotomy w

example (w : ℕ → Bool) :
    (Often (fun n => w n = true) → D_A (pair w).numbers = Set.univ) ∧
    (¬ Often (fun n => w n = true) → ∀ m : ℕ, ∃ r h : ℕ, ∀ e : ℕ, e ≤ m → ∀ z : ℤ,
      (h:ℤ)+e+(pair w).P r*z ∉ D_A (pair w).numbers) := all_or_holes w

example (w v : ℕ → Bool) (h : ¬ Often (fun n => w n=true)) (z : ℤ) :
    z ∈ D_A (pair w).numbers ↔ ∃ i, (pair v).diff i i z :=
  finite_switches w v h z

example (w : ℕ → Bool) :
    moving (pair w).numbers 1 0 ↔ Often (fun n => w n=true) := grids w

example (w : ℕ → Bool) (A : Set ℕ) (R : ℕ)
    (h : near A (pair w).numbers R) (k : near (pair w).numbers A R) :
    HasBoundedGaps (D_A A) ↔ Often (fun n => w n = true) := perturbed w h k

end Erdos332

#print axioms Erdos332.DigitUnion.Family.sizes
#print axioms Erdos332.DigitUnion.Family.growth
#print axioms Erdos332.DigitUnion.Family.pos
#print axioms Erdos332.DigitUnion.Family.divides
#print axioms Erdos332.DigitUnion.Family.tile
#print axioms Erdos332.DigitUnion.Family.split
#print axioms Erdos332.DigitUnion.Family.grow_tile
#print axioms Erdos332.DigitUnion.Family.split_at
#print axioms Erdos332.DigitUnion.Family.margin_start
#print axioms Erdos332.DigitUnion.Family.margin_mono
#print axioms Erdos332.DigitUnion.Family.margins
#print axioms Erdos332.DigitUnion.Family.all_margins
#print axioms Erdos332.DigitUnion.Family.blank
#print axioms Erdos332.DigitUnion.Family.lift_prefix
#print axioms Erdos332.DigitUnion.Family.lap_of_lift
#print axioms Erdos332.DigitUnion.Family.residue_test
#print axioms Erdos332.DigitUnion.Family.cell_sub
#print axioms Erdos332.DigitUnion.Family.seam
#print axioms Erdos332.DigitUnion.Family.scale
#print axioms Erdos332.DigitUnion.Family.positive
#print axioms Erdos332.DigitUnion.Family.same_tail
#print axioms Erdos332.DigitUnion.Family.active
#print axioms Erdos332.DigitUnion.Family.digits
#print axioms Erdos332.DigitUnion.Family.miss
#print axioms Erdos332.DigitUnion.Family.late
#print axioms Erdos332.DigitUnion.Family.persist
#print axioms Erdos332.DigitUnion.Family.recurrent_mem
#print axioms Erdos332.DigitUnion.Family.pick
#print axioms Erdos332.DigitUnion.Family.decomposition
#print axioms Erdos332.DigitUnion.Family.hole
#print axioms Erdos332.DigitUnion.Family.blocked
#print axioms Erdos332.DigitUnion.Family.repeated_holes
#print axioms Erdos332.DigitUnion.Family.decide_union
#print axioms Erdos332.DigitUnion.Family.ordinary
#print axioms Erdos332.DigitUnion.Family.subgroup
#print axioms Erdos332.DigitUnion.Family.sufficient
#print axioms Erdos332.DigitUnion.by_digits
#print axioms Erdos332.DigitUnion.hit_spec
#print axioms Erdos332.DigitUnion.full_spec
#print axioms Erdos332.DigitUnion.top_spec
#print axioms Erdos332.DigitUnion.signal
#print axioms Erdos332.DigitUnion.digit_test
#print axioms Erdos332.DigitUnion.cycle_test
#print axioms Erdos332.DigitUnion.Octal.table
#print axioms Erdos332.DigitUnion.Octal.thin
#print axioms Erdos332.DigitUnion.Octal.always
#print axioms Erdos332.DigitUnion.Octal.ordinary
#print axioms Erdos332.DigitUnion.Octal.live_iff
#print axioms Erdos332.DigitUnion.Octal.dichotomy
#print axioms Erdos332.DigitUnion.Octal.all_or_holes
#print axioms Erdos332.DigitUnion.Family.project
#print axioms Erdos332.DigitUnion.Family.unpack
#print axioms Erdos332.DigitUnion.Family.exact_width
#print axioms Erdos332.DigitUnion.Family.short_lift
#print axioms Erdos332.DigitUnion.Family.positive_grid
#print axioms Erdos332.DigitUnion.moving_width
#print axioms Erdos332.DigitUnion.moving_sufficient
#print axioms Erdos332.DigitUnion.Octal.transport
#print axioms Erdos332.DigitUnion.Octal.powers
#print axioms Erdos332.DigitUnion.Octal.move
#print axioms Erdos332.DigitUnion.Octal.transfer
#print axioms Erdos332.DigitUnion.Octal.same_pure
#print axioms Erdos332.DigitUnion.Octal.live_self
#print axioms Erdos332.DigitUnion.Octal.finite_switches
#print axioms Erdos332.DigitUnion.transfer_width
#print axioms Erdos332.DigitUnion.stable
#print axioms Erdos332.DigitUnion.Octal.grids
#print axioms Erdos332.DigitUnion.Octal.perturbed
