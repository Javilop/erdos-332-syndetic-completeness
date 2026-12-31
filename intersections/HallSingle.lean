import HallWidth

/-! No mask. The game threshold collapses to a reciprocal integer or zero. -/
namespace Erdos332.Quota.Hall
open Finset Erase
open scoped Classical
set_option autoImplicit false

def guarantee (A S : Set ℕ) (p q : ℕ) :=
  ∀ T, positive T → thick T → atMost A (T ∩ S) p q

def success (S X : Set ℕ) :=
  ∀ T, positive T → thick T → ¬avoids X (T ∩ S)

variable {A S X : Set ℕ} {p q : ℕ}

theorem guaranteed (ha : cofinal A) (g : ℕ → ℕ) (hq : 0 < q) :
    guarantee A S p q ↔ ∀ X, shifted (sample g A) p q X → success S X := by
  refine ⟨fun h _ hx T ht hu => force ha g (h T ht hu) hx,?_⟩
  intro h T ht hu
  exact (one_mask ha g (U := T ∩ S) (fun d hd => ht d hd.1) hq).mpr
    (fun Y hy => h Y hy T ht hu)

theorem exact_mask (ha : cofinal A) (hq : 0 < q) :
    guarantee A S p q ↔ ∃ e, valid e A ∧ ∀ X, above e p q X → success S X := by
  constructor
  · intro h
    let g : ℕ → ℕ := fun _ => 0
    exact ⟨sample g A,⟨sample_mono ha g,sample_inside ha g⟩,
      fun X hx => (guaranteed ha g hq).mp h X (shift_zero hx)⟩
  rintro ⟨e,he,h⟩ T ht hu
  exact (best_mask ha (U := T ∩ S) (fun d hd => ht d hd.1) hq).mp
    ⟨e,he,fun Y hy => h Y hy T ht hu⟩

theorem no_mask (X : Set ℕ) : success Set.univ X ↔ HasBoundedGaps (D_A X) := by
  simp only [success,Set.inter_univ]
  constructor
  · intro h
    by_contra hn
    obtain ⟨T,ht,hu,hv⟩ := (obstruction X).mp hn
    exact h T ht hu hv
  intro h T ht hu hv
  exact (obstruction X).mpr ⟨T,ht,hu,hv⟩ h

theorem collapse (ha : cofinal A) (hq : 0 < q) :
    (∀ T, positive T → thick T → atMost A T p q) ↔
      ∀ k : ℕ, k*p < q → rankAtLeast A (k+1) := by
  have he : guarantee A Set.univ p q ↔ attainable A p q := by
    rw [exact_mask ha hq]
    simp only [attainable,sound,valid,no_mask,and_assoc]
  simpa only [guarantee,Set.inter_univ,threshold] using he.trans (exact_threshold A p hq)

theorem unmasked (ha : cofinal A) (g : ℕ → ℕ) (hq : 0 < q) :
    threshold A p q ↔ ∀ X, shifted (sample g A) p q X → HasBoundedGaps (D_A X) := by
  have he := guaranteed (p := p) (S := Set.univ) ha g hq
  simp only [guarantee,Set.inter_univ,no_mask] at he
  exact (collapse (p := p) ha hq).symm.trans he

theorem with_tolerance (ha : cofinal A) (g : ℕ → ℕ) (hq : 0 < q) :
    threshold A p q ↔ ∀ X, movingAbove (sample g A) p q X → HasBoundedGaps (D_A X) := by
  rw [← mobile_exact (sample_mono ha g) hq]
  refine ⟨fun h X hx => (unmasked ha g hq).mp h X (shift_zero hx),?_⟩
  intro h
  exact necessary ⟨_,sample_mono ha g,sample_inside ha g,h⟩

end Erdos332.Quota.Hall
