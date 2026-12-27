import Answer332
import Online332

/-! A strictly causal membership test and the inheritance guarantee.
The announcement at n does not inspect the membership of n itself. -/
namespace Erdos332
open Set Staircase Online
open scoped Classical
set_option autoImplicit false

noncomputable def tapeOf (A : Set ℕ) : Tape := fun n => decide (n ∈ A)

theorem restore (A : Set ℕ) : ones (tapeOf A) = A := by
  ext n
  simp [ones,tapeOf]

noncomputable def paint (C : ℕ) (A : Set ℕ) := colours C id (tapeOf A)

theorem blind (C : ℕ) {A B : Set ℕ} (n : ℕ) (h : ∀ i < n, i ∈ A ↔ i ∈ B) :
    paint C A n = paint C B n := by
  apply causal
  intro i hi
  simp [tapeOf,h i hi]

theorem paint_bound (C : ℕ) (A : Set ℕ) :
    (∀ v, ∃ n ∈ A, paint C A n = v) ↔ Bound A C := by
  have H := (sharp_partition (tapeOf A) C id (fun n => ⟨n,fun _ e => e⟩)).1
  unfold Visits at H
  rw [restore] at H
  exact H

theorem inherits (C : ℕ) (A : Set ℕ)
    (h : ∀ v, ∃ n ∈ A, paint C A n = v) (v : ℕ) :
    Bound {n | n ∈ A ∧ paint C A n = v} C := by
  have H := (sharp_partition (tapeOf A) C id (fun n => ⟨n,fun _ e => e⟩)).2.2.1
  unfold Visits Splits part at H
  rw [restore] at H
  exact H h v

theorem causal_iff (A : Set ℕ) :
    (∃ C : ℕ, ∀ v, ∃ n ∈ A, paint C A n = v) ↔ erdos_332.answer A :=
  exists_congr fun C => (paint_bound C A).trans (excursions_iff A C).symm

theorem one_pass (A : Set ℕ) (b : ℕ → ℕ) (hb : Grows b) (C : ℕ) :
    (∀ N, ∃ n ≥ N, streamScore (tapeOf A) b n ≤ C) ↔ Excursions A C := by
  rw [stream_recover _ _ hb,restore,excursions_iff]

end Erdos332
