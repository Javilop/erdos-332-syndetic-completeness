import SharpSplit332
import Replay332

/-! Known and unknown signed bounds. For each C there is a strictly causal
colour rule recognizing the whole class at that bound. The same rule splits
every accepted input into countably many sets with that bound. In contrast,
there is no single bounded-anticipation rule even for two sets and unspecified
output constants across the union of the classes. -/

namespace Erdos332.Online

open Staircase Set
set_option autoImplicit false

theorem general (a : Tape) :
    HasBoundedGaps (D_A (ones a)) ↔ ∃ C, Visits a (colours C id a) :=
  exists_congr (fun C => (sharp_partition a C id (fun n => ⟨n,fun _ e => e⟩)).1.symm)

/-- In particular, if the constant supplied is optimal, so is the bound for
every individual colour and every superset of it within the input. -/
theorem optimal_subsets (a : Tape) (C : ℕ) (hc : Bound (ones a) C)
    (hmin : ∀ k < C, ¬Bound (ones a) k) (v : ℕ) (X : Set ℕ)
    (h₁ : part a (colours C id a) v ⊆ X) (h₂ : X ⊆ ones a) :
    Bound X C ∧ ∀ k < C, ¬ Bound X k := by
  have hb : Grows id := fun i => ⟨i,fun _ hi => hi⟩
  exact ⟨bound_mono h₁ (splits_of_bound hb hc v),fun k hk he => hmin k hk (bound_mono h₂ he)⟩

end Erdos332.Online

namespace Erdos332.Anticipation

open Set Staircase Online
set_option autoImplicit false

/-- A single rule, given no input bound, may choose any two output bounds. -/
def UniversalRule (h : ℕ → ℕ) : Prop :=
  ∃ R : Tape → Tape, Reads h R ∧
    ∀ a : Tape, HasBoundedGaps (D_A (ones a)) →
      HasBoundedGaps (D_A (ones a ∩ ones (R a))) ∧
      HasBoundedGaps (D_A (ones a \ ones (R a)))

/-- The rule in the known-bound direction makes the colour decision strictly
before reading the current input bit. -/
theorem known (C : ℕ) :
    ∃ R : Tape → Tape, (∀ a a' n, agree n a a' → R a n = R a' n) ∧
      ∀ a, Bound (ones a) C →
        Bound (ones a ∩ ones (R a)) C ∧ Bound (ones a \ ones (R a)) C := by
  let R : Tape → Tape := fun a n => decide (colours C id a n = 0)
  have hg : Grows id := fun i => ⟨i,fun _ hi => hi⟩
  refine ⟨R,?_,?_⟩
  · intro a a' n hn
    simp only [R,causal C id hn]
  · intro a ha
    have hs := splits_of_bound hg ha
    constructor
    · apply bound_mono _ (hs 0)
      intro x hx
      exact ⟨hx.1,decide_eq_true hx.2⟩
    · apply bound_mono _ (hs 1)
      intro x hx
      exact ⟨hx.1,fun he => absurd (of_decide_eq_true he)
        (show colours C id a x ≠ 0 from hx.2.symm ▸ Nat.one_ne_zero)⟩

private theorem cofinite_to_bound {A : Set ℕ} (h : Cofrequent A) :
    HasBoundedGaps (D_A A) := by
  obtain ⟨L,hl⟩ := h
  refine ⟨2*L+2,by omega,fun z => ?_⟩
  by_cases hz : L < z.natAbs
  · exact ⟨z,hl z hz,le_rfl,by omega⟩
  exact ⟨(L:ℤ)+1,hl _ (by omega),by omega,by omega⟩

private theorem nontrivial {A : Set ℕ} (h : HasBoundedGaps (D_A A)) :
    ¬D_A A ⊆ {0} := by
  obtain ⟨_,_,hh⟩ := h
  obtain ⟨z,hz,h₁,_⟩ := hh 1
  intro hn
  have : z = 0 := hn hz
  omega

/-- Exact threshold for preserving the #332 conclusion itself, without
asking for equality of recurring sets or prescribing either output bound. -/
theorem universal_iff (h : ℕ → ℕ) : UniversalRule h ↔ Grows h := by
  have hb : Grows id := fun i => ⟨i,fun _ hi => hi⟩
  constructor
  · rintro ⟨R,hr,hs⟩
    apply grows_of_weak hb
    refine ⟨R,hr,fun a ha _ _ => ?_⟩
    obtain ⟨h₁,h₂⟩ := hs a (cofinite_to_bound ha)
    exact ⟨nontrivial h₁,nontrivial h₂⟩
  · intro hh
    obtain ⟨F,_,hr,hout⟩ := strong_of_grows hh hb
    refine ⟨fun a => F a 0,hr 0,fun a ha => ?_⟩
    obtain ⟨hd,hp,_,_⟩ := hout a
    have hv (v : ℕ) (X : Set ℕ) (hs : ones (F a v) ⊆ X) :
        HasBoundedGaps (D_A X) := by
      have h' : HasBoundedGaps (D_A (ones (F a v))) := by rwa [(hp v).2]
      obtain ⟨C,hC⟩ := h'
      exact ⟨C,bound_mono hs hC⟩
    exact ⟨hv 0 _ (fun n hn => ⟨(hp 0).1 hn,hn⟩),
      hv 1 _ (fun n hn => ⟨(hp 1).1 hn,disjoint_left.mp (hd (by decide : (1:ℕ) ≠ 0)) hn⟩)⟩

end Erdos332.Anticipation
