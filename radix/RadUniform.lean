import RadExact

/-! Pointwise versus common width over all schedules, with an explicit scale bound. -/
namespace Erdos332.Radix
open Erdos332.Orbit
set_option autoImplicit false

namespace System
variable (s : System)

def V (i : ℕ) := thick (residues (s.base i) (s.digit i))

def safe (k : ℕ) :=
  ∀ i ≥ k, s.V i ∧ (¬s.U i → From s.C (i+1) ∧ Often s.J)

theorem necessary_cut {m i : ℕ} (h : width s.cantor m) (hm : m ≤ s.size i+1) :
    s.V i ∧ (¬s.U i → From s.C (i+1) ∧ Often s.J) := by
  have hf := s.all_F h
  have hstep : lap (s.size i*s.base i) (join (s.size i) (s.tile i) (s.digit i)) m :=
    hf (i+1)
  refine ⟨(step_lap.mp hstep).pair (s.valid_tile i) hm,?_⟩
  intro hu
  have hg : ¬s.G (i+1) m := fun q =>
    hu (pad_force (s.valid_tile i) (b:=s.base i) (E:=s.digit i) q hm)
  constructor
  · intro j hj
    by_contra hc
    exact hg (s.G_down hj (catch_pad (s.valid_tile j) hc (hf (j+1))))
  by_contra hj
  exact hg (s.all_G h hj _)

theorem sufficient_cut {k m : ℕ} (hs : s.safe k) (hg : s.G k m) :
    width s.cantor m := by
  classical
  by_cases hu : From s.U k
  · exact s.padded_suffices hu hg
  have hb : ∃ i, k ≤ i ∧ ¬s.U i := by
    by_contra h
    exact hu (fun i hi => by by_contra h';exact h ⟨i,hi,h'⟩)
  let i := Nat.find hb
  have hi : k ≤ i ∧ ¬s.U i := Nat.find_spec hb
  have hv := (hs i hi.1).1
  obtain ⟨hc,hj⟩ := (hs i hi.1).2 hi.2
  have hp (j : ℕ) (hl : k ≤ j) (hr : j ≤ i) : s.G j m := by
    induction hl with
    | refl => exact hg
    | @step j hl ih =>
      have hgood : s.U j := by
        by_contra h'
        exact Nat.find_min hb (show j < Nat.find hb from hr) ⟨hl,h'⟩
      exact pad_keep (s.valid_tile j) hgood (ih (by omega))
  apply (s.one_lap hc hj).mpr
  change lap (s.size i*s.base i) (join (s.size i) (s.tile i) (s.digit i)) m
  exact step_lap.mpr (lap.fill (s.valid_tile i) (hp i hi.1 le_rfl) hv)

theorem finite_cut {k : ℕ} (hs : s.safe k) :
    width s.cantor (s.size k+s.size k) :=
  s.sufficient_cut hs (lap.trivialBound ((s.valid_tile k).pad (Nat.le_add_right _ _)))

theorem optimal_cut {k m : ℕ} (hs : s.safe k) (hcj : ¬(From s.C k ∧ Often s.J)) :
    width s.cantor m ↔ s.G k m := by
  refine ⟨fun h => ?_,s.sufficient_cut hs⟩
  by_cases hj : Often s.J
  · have hb : ∃ i, k ≤ i ∧ ¬s.C i := by
      by_contra ht
      exact hcj ⟨fun i hi => by by_contra hh;exact ht ⟨i,hi,hh⟩,hj⟩
    obtain ⟨i,hi,hb'⟩ := hb
    exact s.G_down hi (catch_pad (s.valid_tile i) hb' (s.all_F h (i+1)))
  exact s.all_G h hj k

theorem finite_test {k m : ℕ} (hm : m ≤ k+1) :
    width s.cantor m ↔ s.safe k ∧
      ((From s.C k ∧ Often s.J ∧ s.F k m) ∨ s.G k m) := by
  constructor
  · intro h
    have hs : s.safe k := by
      intro i hi
      have := s.size_gt i
      exact s.necessary_cut h (by omega)
    refine ⟨hs,?_⟩
    by_cases hj : From s.C k ∧ Often s.J
    · exact Or.inl ⟨hj.1,hj.2,s.all_F h k⟩
    exact Or.inr ((s.optimal_cut hs hj).mp h)
  rintro ⟨hs,h|h⟩
  · exact (s.one_lap h.1 h.2.1).mpr h.2.2
  exact s.sufficient_cut hs h

theorem width_widen {A : Set ℕ} {m n : ℕ} (h : width A m) (hm : m ≤ n) : width A n :=
  (sharp _ _).mp fun i => ((sharp _ _).mpr h i).widen hm

/-- Only sizes at a fixed depth need be bounded over the family. -/
theorem uniform (L : Set System)
    (bound : ∀ k, ∃ d, ∀ t ∈ L, System.size t k ≤ d) :
    (∃ m, ∀ t ∈ L, width (System.cantor t) m) ↔
      ∃ k, ∀ t ∈ L, System.safe t k := by
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨m,fun t ht i hi => t.necessary_cut (hm t ht) ?_⟩
    have := t.size_gt i
    omega
  rintro ⟨k,hk⟩
  obtain ⟨d,hd⟩ := bound k
  exact ⟨d+d,fun t ht => width_widen (t.finite_cut (hk t ht)) (Nat.add_le_add (hd t ht) (hd t ht))⟩

end System

end Erdos332.Radix
