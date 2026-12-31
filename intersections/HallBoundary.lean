import HallPositive

/-! A single positive-fraction hypothesis for Erdős and Graham, and the converse to the finite rank test. -/
namespace Erdos332.Quota.Hall
open Finset Erase
open scoped Classical
set_option autoImplicit false

variable {ι : Type*} {k : ℕ} {p q : ι → ℕ}

theorem finite_boundary [Fintype ι] (hk : 2 ≤ k) (hq : ∀ i, 0 < q i) :
    barrier k p q ↔ ∀ A, rankAtLeast A k →
      ∃ E : ι → ℕ → ℕ, (∀ i, valid (E i) A) ∧ ∀ X : ι → Set ℕ,
        (∀ i, above (E i) (p i) (q i) (X i)) → jointly X := by
  constructor
  · intro hb A ha
    have hc := has_sites (smaller_rank ha (show 1 ≤ k by omega))
    exact (joint_iff (A := fun _ => A) (fun _ => hc) hq).mpr (rank_forces ha hb)
  intro h
  by_contra hn
  obtain ⟨A,_,_,ha,_,hd⟩ := defeat hk hq hn
  obtain ⟨E,he,hf⟩ := h A ha
  obtain ⟨X,hx,hs⟩ := hd E he
  obtain ⟨m,hm,hw⟩ := hf X (fun i => (hx i).2)
  obtain ⟨d,hD,hl,_⟩ := (signed (X := X) hm).mp hw 1 (by decide)
  obtain ⟨i,hi⟩ := hs d hl
  exact hi (hD i)

/-- The reference, list and threshold are independent of all the inputs and their number. -/
noncomputable def master (g : ℕ → ℕ) := sample g (model 0)

theorem master_properties (g : ℕ → ℕ) :
    StrictMono (master g) ∧ (∀ i, g i ≤ master g i) ∧ zeroBanach (Set.range (master g)) ∧
    (∀ X, ¬zeroBanach X → movingAbove (master g) 0 1 X) ∧
    movingAbove (master g) 0 1 (Set.range (master g)) := by
  have ha := threshold_sites (by decide : 0 < 1) (necessary model_zero)
  have he := sample_mono ha g
  refine ⟨he,sample_floor ha g,?_,fun X h => classical_case he h,
    movable_above (full_above (by decide : 0 < 1) (Set.Subset.refl _))⟩
  intro r hr
  obtain ⟨N,hN⟩ := model_sparse 0 r hr
  refine ⟨N,fun l hl z => le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (hN l hl z)⟩
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,sample_inside ha g (mem_filter.mp hx).2⟩

theorem finite_inputs [Fintype ι] [Nonempty ι] (g : ℕ → ℕ) (X : ι → Set ℕ)
    (h : ∀ i, movingAbove (master g) 0 1 (X i)) :
    HasBoundedGaps {d : ℤ | ∀ i, d ∈ D_A (X i)} :=
  positive_joint ((at_zero _).mp model_zero) g X h

/-- Only one-point counts on translates of a fixed list appear in the hypothesis. -/
def erdos_332.answer (X : Set ℕ) := movingAbove (master (fun _ => 0)) 0 1 X

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := by
  intro h
  have ht := finite_inputs (fun _ => 0) (fun _ : Unit => A) (fun _ => h)
  simpa only [forall_const,Set.ofPred_mem_eq] using ht

end Erdos332.Quota.Hall
