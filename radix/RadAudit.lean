import RadFactorial
import RadBridge
import RadDecimal

/-! Retype the external signature, the digit tests, the block sandwich and the outputs.
No graph hypothesis and no assumption on recurring differences in the input. -/
namespace Erdos332
open Radix Orbit
open scoped Classical
set_option autoImplicit false

example (s : Radix.System) :
    (∃ m : ℕ, m > 0 ∧ ∀ z : ℤ, ∃ d ∈ {d : ℤ | Set.Infinite {t : ℕ × ℕ |
      t.1 ∈ {x | ∀ i, (x / s.size i) % s.base i ∈ s.digit i} ∧
      t.2 ∈ s.byDigits ∧ (t.1 : ℤ) - t.2 = d}}, z ≤ d ∧ d < z + (m : ℤ)) ↔
    ((∃ r, ∀ i ≥ r, s.C i) ∧ (∀ r, ∃ i ≥ r, s.J i)) ∨
      ∃ r, ∀ i ≥ r, s.U i := s.digits_classify

example (s : Radix.System) :
    s.cantor = {x | ∃ n, x ∈ s.tile n} := s.union_tiles

example (s : Radix.System) (i : ℕ) :
    s.C i ↔ ∀ j < s.base i, ∃ a ∈ s.digit i, ∃ c ∈ s.digit i,
      a=j+c ∨ s.base i+a=j+c := cyclic_iff (s.valid i)

example (s : Radix.System) (i : ℕ) :
    s.U i ↔ ∀ j < s.base i, ∃ a ∈ s.digit i, ∃ c ∈ s.digit i,
      a=j+c ∨ a=j+1+c := paired_iff (s.valid i)

example (p h m : ℕ) (S B : Set ℕ) (t : Tile p S) (hb : ∃ i ∈ B, 0 < i)
    (hh : h < p) :
    let r := if (∃ i ∈ B, i+1 ∈ B) then p else p+p
    (test (bit (join p S B)) r m → lap r S m) ∧
    (lap r S m → test (bit (join p S B)) h m) := squeeze t hb hh

example (s : Radix.System) (r m : ℕ) (hc : From s.C r) (hj : Often s.J) :
    width s.cantor m ↔ lap (s.size r) (s.tile r) m := s.one_lap hc hj

example (s : Radix.System) (r m : ℕ) (hu : From s.U r) (hx : ¬(Beyond s.C ∧ Often s.J)) :
    width s.cantor m ↔ lap (s.size r+s.size r) (s.tile r) m := s.two_laps hu hx

example (s : Radix.System) (k m : ℕ) (hs : s.safe k) (hx : ¬(From s.C k ∧ Often s.J)) :
    width s.cantor m ↔ s.G k m := s.optimal_cut hs hx

example (a : ℕ → Mask) (r p : ℕ) (hp : 0 < p) (he : ∀ i ≥ r, a (i+p) = a i) :
    accepts a r p = true ↔ HasBoundedGaps (D_A (code a).byDigits) :=
  Radix.System.finite_certificate a hp he

example (a : Mask) (m : ℕ) :
    width a.integers m ↔ 0 < a.cost ∧ a.cost ≤ m := a.correct m

example (L : Set Radix.System)
    (hb : ∀ k, ∃ d, ∀ t ∈ L, Radix.System.size t k ≤ d) :
    (∃ m, ∀ t ∈ L, width (Radix.System.cantor t) m) ↔
      ∃ k, ∀ t ∈ L, Radix.System.safe t k := Radix.System.uniform L hb

example (s : Radix.System) (A : Set ℕ) (hc : s.containsTiles A)
    (hl : s.localCopies A) (m : ℕ) :
    width A m ↔ width s.cantor m := s.local_exact hc hl

example (w : ℕ → Fin 4) : HasBoundedGaps (D_A (Decimal.input w).cantor) ↔
    (Beyond (fun i => (w i).val < 3) ∧ Often (fun i => 2 ≤ (w i).val)) ∨
    Beyond (fun i => (w i).val = 0) := Decimal.parity w

example (p R h m b : ℕ) (S E : Set ℕ) (t : Tile p S) (u : Radix.Top S R)
    (k : Peak (residues b E) h) (hh : 2 ≤ h) :
    lap (p*b) (join p S E) m ↔ lap (p+p) S m ∧ p*h ≤ m+2*R := exact_single t u k hh

example (p R h m b : ℕ) (S E : Set ℕ) (t : Tile p S) (u : Radix.Top S R)
    (k : Peak (residues (b+b) E) h) (hh : 2 ≤ h) :
    lap (p*b+p*b) (join p S E) m ↔ lap (p+p) S m ∧ p*h ≤ m+2*R := exact_double t u k hh

example (a q : ℕ) (h : a ≤ q) (hq : 0 < q) :
    HasBoundedGaps (D_A (Factorial.input h hq).sys.cantor) ↔ q < 2*a :=
  Factorial.threshold h hq

example (a q r m : ℕ) (h : a ≤ q) (hq : 0 < q) (ha : q < 2*a)
    (lo : (2*a-q)*(2*r+1) < q) (hi : q ≤ (2*a-q)*(2*r+3)) :
    width (Factorial.input h hq).sys.cantor m ↔
      2*(Factorial.input h hq).sys.size (2*r) ≤ m+2*(Factorial.input h hq).R (2*r) :=
  Factorial.last h hq ha r m lo hi

example (m : ℕ) :
    width (Factorial.input (a:=3) (q:=5) (by decide) (by decide)).sys.cantor m ↔ 8 ≤ m :=
  Factorial.three_fifths m

example (m : ℕ) :
    width (Factorial.input (a:=59) (q:=100) (by decide) (by decide)).sys.cantor m ↔ 128 ≤ m :=
  Factorial.fifty_nine m

example :
    ¬HasBoundedGaps (D_A (Factorial.input (a:=1) (q:=2) (by decide) (by decide)).sys.cantor) :=
  Factorial.one_half

end Erdos332

#print axioms Erdos332.Radix.Tile.pos
#print axioms Erdos332.Radix.mark.center
#print axioms Erdos332.Radix.mark.zero
#print axioms Erdos332.Radix.spanOK.mono
#print axioms Erdos332.Radix.spanOK.single
#print axioms Erdos332.Radix.lap.first
#print axioms Erdos332.Radix.lap.trivialBound
#print axioms Erdos332.Radix.Tile.pad
#print axioms Erdos332.Radix.mark.near
#print axioms Erdos332.Radix.spanOK.hole
#print axioms Erdos332.Radix.spanOK.pair
#print axioms Erdos332.Radix.lap.fill
#print axioms Erdos332.Radix.Tile.joined
#print axioms Erdos332.Radix.mark.expand
#print axioms Erdos332.Radix.step_lap
#print axioms Erdos332.Radix.step_pad
#print axioms Erdos332.Radix.Tile.missing
#print axioms Erdos332.Radix.single_back
#print axioms Erdos332.Radix.single_keep
#print axioms Erdos332.Radix.catch_pad
#print axioms Erdos332.Radix.pad_back
#print axioms Erdos332.Radix.pad_keep
#print axioms Erdos332.Radix.pad_force
#print axioms Erdos332.Radix.circle_repeat
#print axioms Erdos332.Radix.mark.window
#print axioms Erdos332.Radix.lap.rows
#print axioms Erdos332.Radix.lap.realize
#print axioms Erdos332.Radix.Tile.split
#print axioms Erdos332.Radix.panel.matching
#print axioms Erdos332.Radix.panel.single
#print axioms Erdos332.Radix.panel.double
#print axioms Erdos332.Radix.traceOK.bound
#print axioms Erdos332.Radix.traceOK.lower
#print axioms Erdos332.Radix.amass
#print axioms Erdos332.Radix.joined_single
#print axioms Erdos332.Radix.joined_double
#print axioms Erdos332.Radix.Tile.cell
#print axioms Erdos332.Radix.Tile.neighbors
#print axioms Erdos332.Radix.Tile.single_model
#print axioms Erdos332.Radix.Tile.double_model
#print axioms Erdos332.Radix.Tile.single_obstruction
#print axioms Erdos332.Radix.Tile.double_obstruction
#print axioms Erdos332.Radix.squeeze
#print axioms Erdos332.Radix.residues.shift
#print axioms Erdos332.Radix.residues.neg
#print axioms Erdos332.Radix.cyclic_iff
#print axioms Erdos332.Radix.paired_iff
#print axioms Erdos332.Radix.paired.nonzero
#print axioms Erdos332.Radix.System.size_gt
#print axioms Erdos332.Radix.System.valid_tile
#print axioms Erdos332.Radix.System.tail_zero
#print axioms Erdos332.Radix.System.tail_join
#print axioms Erdos332.Radix.System.digit_mem
#print axioms Erdos332.Radix.System.touch_tail
#print axioms Erdos332.Radix.System.tile_factor
#print axioms Erdos332.Radix.System.tile_in
#print axioms Erdos332.Radix.System.initial
#print axioms Erdos332.Radix.System.union_tiles
#print axioms Erdos332.Radix.System.isolated
#print axioms Erdos332.Radix.not_often
#print axioms Erdos332.Radix.not_beyond
#print axioms Erdos332.Radix.System.F_back
#print axioms Erdos332.Radix.System.G_back
#print axioms Erdos332.Radix.System.F_down
#print axioms Erdos332.Radix.System.G_down
#print axioms Erdos332.Radix.System.G_implies_F
#print axioms Erdos332.Radix.System.C_tail
#print axioms Erdos332.Radix.System.U_tail
#print axioms Erdos332.Radix.System.capture
#print axioms Erdos332.Radix.System.force
#print axioms Erdos332.Radix.System.all_F
#print axioms Erdos332.Radix.System.all_G
#print axioms Erdos332.Radix.System.one_lap
#print axioms Erdos332.Radix.System.padded_suffices
#print axioms Erdos332.Radix.System.need_padded
#print axioms Erdos332.Radix.System.two_laps
#print axioms Erdos332.Radix.System.classify
#print axioms Erdos332.Radix.System.first_F
#print axioms Erdos332.Radix.System.first_G
#print axioms Erdos332.Radix.System.trichotomy
#print axioms Erdos332.Radix.periodic_beyond
#print axioms Erdos332.Radix.periodic_often
#print axioms Erdos332.Radix.code_C
#print axioms Erdos332.Radix.code_U
#print axioms Erdos332.Radix.code_J
#print axioms Erdos332.Radix.Mask.correct
#print axioms Erdos332.Radix.accepts_iff
#print axioms Erdos332.Radix.System.necessary_cut
#print axioms Erdos332.Radix.System.sufficient_cut
#print axioms Erdos332.Radix.System.finite_cut
#print axioms Erdos332.Radix.System.optimal_cut
#print axioms Erdos332.Radix.System.finite_test
#print axioms Erdos332.Radix.System.width_widen
#print axioms Erdos332.Radix.System.uniform
#print axioms Erdos332.Radix.Decimal.table
#print axioms Erdos332.Radix.Decimal.parity
#print axioms Erdos332.Radix.System.contains_transfer
#print axioms Erdos332.Radix.System.local_transfer
#print axioms Erdos332.Radix.System.local_exact
#print axioms Erdos332.Radix.System.digits_spec
#print axioms Erdos332.Radix.System.digits_classify
#print axioms Erdos332.Radix.System.finite_certificate
#print axioms Erdos332.Radix.System.arbitrary_set
#print axioms Erdos332.Radix.System.local_classify
#print axioms Erdos332.Radix.span_upper
#print axioms Erdos332.Radix.span_lower
#print axioms Erdos332.Radix.span_exact
#print axioms Erdos332.Radix.Top.update
#print axioms Erdos332.Radix.exact_single
#print axioms Erdos332.Radix.exact_double
#print axioms Erdos332.Radix.Segment.valid
#print axioms Erdos332.Radix.Segment.top
#print axioms Erdos332.Radix.Segment.cyclic_test
#print axioms Erdos332.Radix.Segment.paired_test
#print axioms Erdos332.Radix.Segment.touch_test
#print axioms Erdos332.Radix.Segment.inside
#print axioms Erdos332.Radix.Segment.sided
#print axioms Erdos332.Radix.Segment.small_gap
#print axioms Erdos332.Radix.Segment.long_gap
#print axioms Erdos332.Radix.RangeDigits.topR
#print axioms Erdos332.Radix.RangeDigits.double_formula
#print axioms Erdos332.Radix.RangeDigits.rich
#print axioms Erdos332.Radix.RangeDigits.touches
#print axioms Erdos332.Radix.RangeDigits.criterion
#print axioms Erdos332.Radix.RangeDigits.last_gap
#print axioms Erdos332.Radix.Factorial.rich_test
#print axioms Erdos332.Radix.Factorial.threshold
#print axioms Erdos332.Radix.Factorial.even_place
#print axioms Erdos332.Radix.Factorial.last
#print axioms Erdos332.Radix.Factorial.three_fifths
#print axioms Erdos332.Radix.Factorial.fifty_nine
#print axioms Erdos332.Radix.Factorial.one_half
