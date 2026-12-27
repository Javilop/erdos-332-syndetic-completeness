import SelectContinuous332
import SelectLower332
import SelectUpper332

/-! # The exact anticipation threshold and failure of continuous selection -/

noncomputable section
namespace Erdos332.Select
open Set Staircase Anticipation
open scoped Classical
set_option autoImplicit false


theorem sparse_iff {h g : ℕ → ℕ} (hg : Grows g) {C : ℕ} (hc : 0 < C) :
    Weak h g C ↔ Grows h :=
  ⟨grows_of_weak hg, fun hh => weak_of_known hc (known_of_grows hh C) g⟩

/-- Even selecting a different finite cap for each full-difference
input, with arbitrary drops and no returns, has the same threshold. -/
theorem flexible_iff {h g : ℕ → ℕ} (hg : Grows g) : Flexible h g ↔ Grows h :=
  ⟨grows_of_flexible hg,fun hh => flexible_of_weak
    (weak_of_known (C := 1) (by decide) (known_of_grows hh _) g)⟩

theorem known_iff (h : ℕ → ℕ) {C : ℕ} (hc : 0 < C) :
    Known h C ↔ Grows h := by
  have hi : Grows id := fun N => ⟨N,fun _ hj => hj⟩
  exact ⟨fun hs => grows_of_weak hi (weak_of_known hc hs id),fun hh => known_of_grows hh C⟩

theorem pointwise_iff (h : ℕ → ℕ) {C : ℕ} (hc : 0 < C) :
    (∃ F : Tape → Tape, Reads h F ∧ ∀ a, Bound (ones a) C → Selects a (F a) C) ↔
      Grows h := by
  constructor
  · rintro ⟨F,hr,hs⟩
    have hi : Grows id := fun N => ⟨N,fun _ hj => hj⟩
    apply grows_of_weak (C := C) hi
    refine ⟨F,fun a b _ _ => hr a b,fun a ha => hs a ⟨hc,?_⟩⟩
    intro z
    rw [ha.1]
    exact ⟨z,mem_univ _,le_rfl,by omega⟩
  · intro hg
    obtain ⟨F,hr,hs⟩ := known_of_grows hg C
    exact ⟨F,fun a b n e => hr a b n e n (by omega),hs⟩

theorem domain_subset_locus : Domain ⊆ locus := by
  rintro a ⟨L,hl⟩
  refine ⟨2*L+2,by omega,fun z => ?_⟩
  by_cases hz : L < z.natAbs
  · exact ⟨z,hl z hz,le_rfl,by omega⟩
  · exact ⟨(L:ℤ)+1,hl _ (by omega),by omega,by omega⟩

/-- No behaviour whatsoever is required outside the promise P, even in
the continuity assumption. -/
theorem no_promised_selector {P : Set Tape} (hp : Domain ⊆ P) :
    ¬ ∃ f : P → Tape, Continuous f ∧ ∀ a : P, ∃ C, Selects a.val (f a) C := by
  rintro ⟨f,hc,hs⟩
  let F : Tape → Tape := fun a => if ha : a ∈ P then f ⟨a,ha⟩ else fun _ => false
  have ef (a : P) : F a.val = f a := by simp [F, a.property]
  have con : ContinuousOn F P := by
    rw [continuousOn_iff_continuous_domRestrict,show P.domRestrict F = f from funext ef]
    exact hc
  refine no_continuous_selector ⟨F,con.mono hp,?_⟩
  intro a ha
  have e : F a = f ⟨a,hp ha⟩ := ef ⟨a,hp ha⟩
  rw [e]
  exact hs ⟨a,hp ha⟩

end Erdos332.Select
