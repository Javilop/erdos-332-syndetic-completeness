import RadCantor

/-! The one- and two-lap tests are monotone in the resolution. -/
namespace Erdos332.Radix
open Erdos332.Orbit
set_option autoImplicit false

def Often (P : ℕ → Prop) := ∀ n, ∃ i ≥ n, P i
def From (P : ℕ → Prop) (n : ℕ) := ∀ i ≥ n, P i
def Beyond (P : ℕ → Prop) := ∃ n, From P n

theorem not_often {P : ℕ → Prop} (h : ¬Often P) : Beyond (fun i => ¬P i) := by
  obtain ⟨n,hn⟩ := not_forall.mp h
  exact ⟨n,fun i hi hp => hn ⟨i,hi,hp⟩⟩

theorem not_beyond {P : ℕ → Prop} (h : ¬Beyond P) : Often (fun i => ¬P i) := by
  intro n
  by_contra hn
  exact h ⟨n,fun i hi => by by_contra hp;exact hn ⟨i,hi,hp⟩⟩

namespace System
variable (s : System) {m n i : ℕ}

theorem F_back (h : s.F (i+1) m) : s.F i m :=
  single_back (b:=s.base i) (E:=s.digit i) h

theorem G_back (h : s.G (i+1) m) : s.G i m :=
  pad_back (s.valid_tile i) (s.valid i) h

theorem F_down (hi : n ≤ i) (h : s.F i m) : s.F n m := by
  induction hi with
  | refl => exact h
  | step _ ih => exact ih (s.F_back h)

theorem G_down (hi : n ≤ i) (h : s.G i m) : s.G n m := by
  induction hi with
  | refl => exact h
  | step _ ih => exact ih (s.G_back h)

theorem G_implies_F (h : s.G i m) : s.F i m :=
  (lap.fill (s.valid_tile i) h (X:=Set.univ) (fun _ => Or.inl trivial)).single

theorem C_tail (hc : From s.C n) (h : s.F n m) (hi : n ≤ i) : s.F i m := by
  induction hi with
  | refl => exact h
  | step hi ih => exact single_keep (hc _ hi) ih

theorem U_tail (hu : From s.U n) (h : s.G n m) (hi : n ≤ i) : s.G i m := by
  induction hi with
  | refl => exact h
  | step hi ih => exact pad_keep (s.valid_tile _) (hu _ hi) ih

theorem capture (hc : ¬Beyond s.C) (h : ∀ j, s.F j m) (i : ℕ) : s.G i m := by
  obtain ⟨j,hj,hc'⟩ := not_beyond hc i
  exact s.G_down hj (catch_pad (s.valid_tile j) hc' (h (j+1)))

theorem force (h : ∀ j, s.G j m) : From s.U m := by
  intro i hi
  have := s.size_gt i
  exact pad_force (s.valid_tile i) (b:=s.base i) (E:=s.digit i) (h (i+1)) (by omega)

end System

end Erdos332.Radix
