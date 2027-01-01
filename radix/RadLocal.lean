import RadUniform

/-! The same finite tests apply to unaligned islands and incomplete local copies. -/
namespace Erdos332.Radix
open Erdos332.Orbit
set_option autoImplicit false

namespace System
variable (s : System)

variable {A : Set ℕ} {m : ℕ}

def containsTiles (A : Set ℕ) :=
  ∀ n, ∃ t, ∀ x ∈ s.tile n, t+x ∈ A

def localCopies (A : Set ℕ) :=
  ∀ k, ∃ N, ∀ x ≥ N, x ∈ A → ∃ y, ∀ i < k, x+i ∈ A → y+i ∈ s.cantor

theorem contains_transfer (hc : s.containsTiles A) (hw : width s.cantor m) :
    width A m := by
  intro j
  obtain ⟨d,hd,hl,hr⟩ := hw j
  refine ⟨d,(mem_iff _ _).mpr ?_,hl,hr⟩
  intro N
  obtain ⟨x,y,hx,hy,h1,h2,he⟩ := (mem_iff _ _).mp hd N
  obtain ⟨t,ht⟩ := hc (max x y)
  have := s.size_gt (max x y)
  exact ⟨t+x,t+y,ht x ((s.initial (by omega)).mp hx),ht y ((s.initial (by omega)).mp hy),
    by omega,by omega,by omega⟩

private theorem local_lower {p : ℕ} {S : Set ℕ} (h : s.localCopies A) (t : Tile p S)
    (tr : traceOK s.cantor 0 p S) (hw : width A m) : lap p S m := by
  obtain ⟨N,hn⟩ := h p
  have ht : traceOK A N p S := by
    intro x hx d hd ha hb
    obtain ⟨y,hy⟩ := hn x hx ha
    exact tr y (Nat.zero_le _) d hd (by simpa using hy 0 t.pos (by simpa using ha)) (hy d hd hb)
  exact ht.lower t hw

theorem local_transfer (h : s.localCopies A) (hw : width A m) : width s.cantor m := by
  have hf (i : ℕ) : s.F i m := by
    refine s.local_lower h (s.valid_tile i) ?_ hw
    rw [s.tile_factor i]
    exact joined_single _ _ _
  by_cases hs : Beyond s.C ∧ Often s.J
  · obtain ⟨⟨n,hc⟩,hj⟩ := hs
    exact (s.one_lap hc hj).mpr (hf n)
  have hg (i : ℕ) : s.G i m := by
    by_cases hc : Beyond s.C
    · obtain ⟨n,hn⟩ := not_often (P:=s.J) (fun hj => hs ⟨hc,hj⟩)
      let k := max i n
      refine s.G_down (le_max_left i n)
        (s.local_lower h ((s.valid_tile k).pad (Nat.le_add_right _ _)) ?_ hw)
      rw [s.tile_factor k]
      exact joined_double (s.valid_tile k)
        (s.isolated fun j hj => hn j (le_trans (le_max_right _ _) hj))
    exact s.capture hc hf i
  exact s.padded_suffices (s.force hg) (hg m)

theorem local_exact (hc : s.containsTiles A) (hl : s.localCopies A) :
    width A m ↔ width s.cantor m := ⟨s.local_transfer hl,s.contains_transfer hc⟩

end System

end Erdos332.Radix
