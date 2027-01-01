import MixCode

/-! A finite decision when the comparison bits repeat, even if the radices do not. -/
namespace Erdos332.DigitUnion
open Erdos332.Radix
open Erdos332.Orbit hiding circle
set_option autoImplicit false

variable {ι : Type} (s : ℕ → Level ι) (r p : ℕ)

def cycleSignals :=
  ∀ t ≥ r, (s (t+p)).hit = (s t).hit ∧ (s (t+p)).full = (s t).full ∧
    (s (t+p)).omitTop = (s t).omitTop

def finiteTest [Fintype ι] : Bool :=
  let I := Finset.range (r+p)
  decide ((∀ i, ∃ t ∈ I, r ≤ t ∧ (s t).omitTop i = true) ∧
    (∃ i j, (∃ t ∈ I, r ≤ t ∧ (s t).hit i j = true) ∧
      (∀ t ∈ I, r ≤ t → (s t).full i j = true)))

theorem cycle_test [Fintype ι] (hp : 0 < p) (h : cycleSignals s r p) :
    finiteTest s r p = true ↔
      (∀ i, (build s).thin i) ∧ HasBoundedGaps (D_A (build s).numbers) := by
  have some (P : ℕ → Prop) (per : ∀ t ≥ r, P (t+p) ↔ P t) :
      (∃ t ∈ Finset.range (r+p), r ≤ t ∧ P t) ↔ Often P := by
    rw [periodic_often hp per]
    simp only [Finset.mem_range]
    exact ⟨fun ⟨t,a,b,c⟩ => ⟨t,b,a,c⟩,fun ⟨t,a,b,c⟩ => ⟨t,b,a,c⟩⟩
  have top (i : ι) : (∃ t ∈ Finset.range (r+p), r ≤ t ∧ (s t).omitTop i = true) ↔
      (build s).thin i := by
    rw [top_spec]
    exact some _ (fun t ht => by rw [(h t ht).2.2])
  have hits (i j : ι) : (∃ t ∈ Finset.range (r+p), r ≤ t ∧ (s t).hit i j = true) ↔
      Often (fun t => (s t).hit i j = true) := some _ (fun t ht => by rw [(h t ht).1])
  have full (i j : ι) : (∀ t ∈ Finset.range (r+p), r ≤ t → (s t).full i j = true) ↔
      Beyond (fun t => (s t).full i j = true) := by
    rw [periodic_beyond (r:=r) hp (fun t ht => by rw [(h t ht).2.1])]
    simp only [Finset.mem_range]
    exact ⟨fun a t b c => a t c b,fun a t b c => a t c b⟩
  simp only [finiteTest,decide_eq_true_iff,top,hits,full]
  exact and_congr_right (fun ht => (digit_test s (fun i => (top_spec s i).mp (ht i))).symm)

end Erdos332.DigitUnion
