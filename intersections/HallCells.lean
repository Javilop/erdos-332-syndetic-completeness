import HallCore
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Local independence in a tail and deterministic gluing across a shifted grid. -/
namespace Erdos332.Quota.Hall
open Finset Erase
open scoped Classical
set_option autoImplicit false

variable {A U : Set ℕ} {a b t r : ℕ} {X : Finset ℕ}

theorem diameter_card {H : ℕ} (h : ∀ x ∈ X, ∀ y ∈ X, y-x ≤ H) :
    X.card ≤ H+1 := by
  by_cases hn : X.Nonempty
  · let z := X.min' hn
    have hu : X ⊆ Ico z (z+(H+1)) := by
      intro x hx
      have hh := h z (min'_mem _ _) x hx
      exact mem_Ico.mpr ⟨min'_le _ _ hx,by omega⟩
    exact le_trans (card_le_card hu) (by rw [Nat.card_Ico,Nat.add_sub_cancel_left])
  simp [not_nonempty_iff_eq_empty.mp hn]

theorem uniform_tail (hn : ¬small A U a b) (H : ℕ) :
    ∃ u, ∀ X, late A u X → (∀ x ∈ X, ∀ y ∈ X, y-x ≤ H) →
      ∃ Y ⊆ X, Erase.independent U Y ∧ a*X.card ≤ b*Y.card := by
  have one (k : ℕ) : ∃ u, ∀ X, late A u X → X.card = k →
      (∀ x ∈ X, ∀ y ∈ X, y-x ≤ H) →
      ∃ Y ⊆ X, Erase.independent U Y ∧ a*X.card ≤ b*Y.card := by
    by_cases hz : k = 0
    · refine ⟨0,fun X _ he _ => ⟨∅,empty_subset _,by simp [Erase.independent],?_⟩⟩
      simp [he,hz]
    by_contra hb
    push Not at hb
    apply hn
    refine ⟨k,H,by omega,fun u => ?_⟩
    obtain ⟨X,hx,he,hd,hc⟩ := hb u
    exact ⟨X,hx,he,hd,fun Y hy hi => (hc Y hy hi).le⟩
  choose v hv using one
  refine ⟨(range (H+2)).sup v,fun X hx hd => hv X.card X ?_ rfl hd⟩
  have h : v X.card ≤ (range (H+2)).sup v :=
    le_sup (f := v) (mem_range.mpr (Nat.lt_succ_of_le (diameter_card hd)))
  exact fun x h' => ⟨(hx x h').1,h.trans (hx x h').2⟩

def clear (U : Set ℕ) (r : ℕ) (Y : Finset ℕ) :=
  ∀ x ∈ Y, ∀ y ∈ Y, x < y → y-x ≤ r → y-x ∉ U

theorem cells (B : Band) (t : ℕ) (hk : ∀ x ∈ X, ¬B.cut t x)
    (hl : ∀ W ⊆ X, (∀ x ∈ W, ∀ y ∈ W, y-x ≤ B.L) →
      ∃ Y ⊆ W, Erase.independent U Y ∧ a*W.card ≤ b*Y.card) :
    ∃ Z ⊆ X, clear U B.W Z ∧ a*X.card ≤ b*Z.card := by
  let f := B.cell t
  let W (i : ℕ) := X.filter (fun x => f x = i)
  have short (i : ℕ) : ∀ x ∈ W i, ∀ y ∈ W i, y-x ≤ B.L := by
    intro x hx y hy
    have he : B.cell t y = B.cell t x :=
      (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm
    have h1 := B.low t x
    have h2 := B.high t y
    rw [he] at h2
    unfold Band.shifted at h1 h2
    omega
  choose Y hy hi hc using fun i => hl (W i) (filter_subset _ _) (short i)
  let Z := X.filter (fun x => x ∈ Y (f x))
  have hz : Z ⊆ X := filter_subset _ _
  refine ⟨Z,hz,?_,?_⟩
  · intro x hx y hyy hxy hd
    have he : f y = f x := B.close_cell (hk x (hz hx)) (hk y (hz hyy)) hxy hd
    have hh : y ∈ Y (f y) := (mem_filter.mp hyy).2
    rw [he] at hh
    exact hi _ x (mem_filter.mp hx).2 y hh hxy
  have sub (i : ℕ) : Y i ⊆ Z.filter (fun x => f x = i) := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp (hy i hx)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1,show x ∈ Y (f x) by rw [h2];exact hx⟩,h2⟩
  have hm : Set.MapsTo f Z (X.image f) := fun _ h => mem_image_of_mem f (hz h)
  rw [card_eq_sum_card_image f X,card_eq_sum_card_fiberwise hm,mul_sum,mul_sum]
  exact sum_le_sum (fun i _ => (hc i).trans (Nat.mul_le_mul_left b (card_le_card (sub i))))

end Erdos332.Quota.Hall
