import RadCarry
import RadScale

/-! The graph collapses to two single-digit conditions. All widths are sharp. -/
namespace Erdos332.Radix
open Erdos332.Orbit
set_option autoImplicit false

namespace System
variable (s : System)

variable {m r : ℕ}

theorem all_F (h : width s.cantor m) (i : ℕ) : s.F i m := by
  have ht := (sharp _ _).mpr h (s.size i)
  rw [s.tile_factor i] at ht
  exact (s.valid_tile i).single_obstruction ht

theorem all_G (h : width s.cantor m) (hj : ¬Often s.J) (i : ℕ) : s.G i m := by
  obtain ⟨n,hn⟩ := not_often hj
  let k := max i n
  have ht := (sharp _ _).mpr h (s.size k+s.size k)
  rw [s.tile_factor k] at ht
  have hi : ¬touch (s.tail k) := s.isolated fun j hj => hn j (le_trans (le_max_right _ _) hj)
  exact s.G_down (le_max_left i n) ((s.valid_tile k).double_obstruction hi ht)

theorem one_lap (hc : From s.C r) (hj : Often s.J) :
    width s.cantor m ↔ s.F r m := by
  refine ⟨fun h => s.all_F h r,fun h => (sharp _ _).mp ?_⟩
  intro k
  obtain ⟨i,hi,ha⟩ := hj (max k r)
  have := s.size_gt i
  rw [s.tile_factor i]
  exact (s.valid_tile i).single_model (s.touch_tail ha) (by omega)
    (s.C_tail hc h (by omega))

theorem padded_suffices (hu : From s.U r) (h : s.G r m) : width s.cantor m := by
  apply (sharp _ _).mp
  intro k
  let i := max k r
  have hi := le_max_right k r
  have hh : k < s.size i := lt_of_le_of_lt (le_max_left _ _) (s.size_gt i)
  have hg := s.U_tail hu h hi
  rw [s.tile_factor i]
  by_cases ha : touch (s.tail i)
  · exact (s.valid_tile i).single_model ha hh (s.G_implies_F hg)
  obtain ⟨a,he,hp⟩ := paired.nonzero (s.valid i) (s.two i) (hu i hi)
  exact (s.valid_tile i).double_model ha ⟨a,s.digit_mem he,hp⟩ hh hg

theorem need_padded (hs : ¬(Beyond s.C ∧ Often s.J)) (h : width s.cantor m) :
    ∀ i, s.G i m := by
  by_cases hc : Beyond s.C
  · exact s.all_G h (fun hj => hs ⟨hc,hj⟩)
  exact s.capture hc (s.all_F h)

theorem two_laps (hu : From s.U r) (hs : ¬(Beyond s.C ∧ Often s.J)) :
    width s.cantor m ↔ s.G r m :=
  ⟨fun h => s.need_padded hs h r, s.padded_suffices hu⟩

theorem classify : HasBoundedGaps (D_A s.cantor) ↔
    (Beyond s.C ∧ Often s.J) ∨ Beyond s.U := by
  constructor
  · rintro ⟨m,_,h⟩
    by_cases hs : Beyond s.C ∧ Often s.J
    · exact Or.inl hs
    exact Or.inr ⟨m,s.force (s.need_padded hs h)⟩
  rintro (⟨⟨n,hc⟩,hj⟩|⟨n,hu⟩)
  · have t := s.valid_tile n
    exact ⟨s.size n,t.pos,(s.one_lap hc hj).mpr (lap.trivialBound t)⟩
  have t := (s.valid_tile n).pad (Nat.le_add_right (s.size n) (s.size n))
  exact ⟨_,t.pos,s.padded_suffices hu (lap.trivialBound t)⟩

end System

end Erdos332.Radix
