import Borel

/-! Which collections can a single sufficient condition cover? -/
namespace Erdos332.Reach
open Set
noncomputable section
open scoped Classical
set_option autoImplicit false

def spectrum (x : Tape) := D_A (ones x)

def covers (F : Set Tape) (S : Set ℤ) : Prop :=
  ∀ n : ℕ, ∃ y ∈ F, ∀ d ∈ spectrum y, d.natAbs ≤ n → d ∈ S

def possible (F : Set Tape) : Prop :=
  ∀ S : Set ℤ, covers F S → HasBoundedGaps S

def stable (P : Set Tape) : Prop :=
  ∀ x ∈ P, ∀ y : Tape, (∃ n : ℕ, ∀ i ≥ n, x i = y i) → y ∈ P

def simple (P : Set Tape) : Prop :=
  ∃ U : ℕ → Set Tape, (∀ n, IsOpen (U n)) ∧ P = ⋂ n, U n

def envelope (F : Set Tape) := {x : Tape | covers F (spectrum x)}

theorem mono_gaps {S T : Set ℤ} (h : S ⊆ T) (hg : HasBoundedGaps S) :
    HasBoundedGaps T := by
  obtain ⟨m,hm,hw⟩ := hg
  refine ⟨m,hm,fun z => ?_⟩
  obtain ⟨d,hd,lo,hi⟩ := hw z
  exact ⟨d,h hd,lo,hi⟩

theorem finite_tail (x : Tape) (S : Set ℤ) (n : ℕ)
    (h : ∀ d ∈ spectrum x, d.natAbs ≤ n → d ∈ S) :
    ∃ B : ℕ, ∀ a b, a ∈ ones x → b ∈ ones x → B ≤ a → B ≤ b →
      ((a:ℤ)-b).natAbs ≤ n → (a:ℤ)-b ∈ S := by
  let T := {d : ℤ | d.natAbs ≤ n ∧ d ∉ S}
  have ht : T.Finite := (finite_Icc (-(n:ℤ)) n).subset (fun d hd => by
    have := hd.1
    exact ⟨by omega,by omega⟩)
  have no : ∀ d ∈ T, (witnesses (ones x) d).Finite := by
    intro d hd
    by_contra hn
    exact hd.2 (h d hn hd.1)
  obtain ⟨B,hB⟩ := (((ht.biUnion no).image Prod.fst).bddAbove)
  refine ⟨B+1,?_⟩
  intro a b ha hb hl _ hu
  by_contra he
  have hh : a ≤ B := hB ⟨(a,b),mem_biUnion (show (a:ℤ)-b ∈ T from ⟨hu,he⟩)
    (show (a,b) ∈ witnesses (ones x) ((a:ℤ)-b) from ⟨ha,hb,rfl⟩),rfl⟩
  omega

theorem transfer {x y : Tape} (h : ∃ n : ℕ, ∀ i ≥ n, x i = y i) :
    spectrum x ⊆ spectrum y := by
  obtain ⟨n,hn⟩ := h
  intro d hd
  refine (mem_iff _ _).mpr (fun k => ?_)
  obtain ⟨a,b,ha,hb,h₁,h₂,eq⟩ := (mem_iff _ _).mp hd (k+n)
  exact ⟨a,b,(hn a (by omega)).symm.trans ha,(hn b (by omega)).symm.trans hb,
    by omega,by omega,eq⟩

theorem envelope_stable (F : Set Tape) : stable (envelope F) := by
  intro x hx y he n
  obtain ⟨z,hz,h⟩ := hx n
  exact ⟨z,hz,fun d hd hn => transfer he (h d hd hn)⟩

end
end Erdos332.Reach
