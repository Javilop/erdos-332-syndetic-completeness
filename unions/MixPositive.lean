import MixSeam
import MixLift

/-! A single pair supplies small legal circles at every resolution. -/
namespace Erdos332.DigitUnion
open Erdos332.Radix
open Erdos332.Orbit hiding circle
set_option autoImplicit false

namespace Family
variable {ι : Type} (f : Family ι) {i j : ι} {r n h m : ℕ}

theorem scale [Fintype ι] (ht : ∀ a, f.thin a) (ha : f.live i j)
    (hc : From (f.coversAt i j) r) (h : ℕ) :
    test (bit f.numbers) h (f.P r) := by
  obtain ⟨l,hl⟩ := f.all_margins ht h
  obtain ⟨n,hn,q,hq,hi,hj⟩ := ha (h+r+l)
  have hL : h < f.P n := by have := f.growth n;omega
  have si := f.cell_sub q n hi
  have sj := f.cell_sub q n hj
  have st : Tile (f.P n) (f.cell n q) := ⟨si (f.tile i n).start,fun hx => hx.1⟩
  exact lap.realize st (f.lap_of_lift (f.lift_prefix hc (by omega)) si sj)
    (f.seam hq hL (hl n (by omega)))

theorem positive [Fintype ι] (ht : ∀ a, f.thin a) (ha : f.live i j)
    (hc : From (f.coversAt i j) r) : width f.numbers (f.P r) :=
  (sharp _ _).mp (f.scale ht ha hc)

end Family

end Erdos332.DigitUnion
