import ProbePublic

/-! Auditable statements for the new note. All set quantifiers are unrestricted. -/
namespace Erdos332.Probe
open Set Erdos332.Patch
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- Exactly one natural parameter is chosen before the samples.
The displayed condition contains only arithmetic and positive tests on entries of A. -/
def erdos_332.answer (A : Set ℕ) : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ F : Set ℕ, F.Finite → F.ncard ≤ 2*M →
    (∀ x ∈ F, ∃ E : Finset ℕ, x = ∑ i ∈ E, (3:ℕ)^i) →
    (∃ d : ℕ, 0 < d ∧ ∀ i < M, ∃ x ∈ F, x+(d+i) ∈ F) →
    ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A

theorem full_answer (A : Set ℕ) : erdos_332.answer A ↔ HasBoundedGaps (D_A A) := by
  rw [digit_iff]
  constructor
  · rintro ⟨M,hm,h⟩
    refine ⟨M,hm,?_⟩
    intro F he
    obtain ⟨hf,hc,hn,hr⟩ := (eligible_iff _ _).mpr he
    exact h F hf hn (fun _ hx => hc hx) hr
  · rintro ⟨M,hm,h⟩
    refine ⟨M,hm,?_⟩
    intro F hf hn hc hr
    exact h F ((eligible_iff _ _).mp ⟨hf,fun _ hx => hc _ hx,hn,hr⟩)

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) :=
  (full_answer A).mp

theorem all_collections {ι : Type} (A : ι → Set ℕ) :
    HasBoundedGaps {z | ∀ i, z ∈ D_A (A i)} ↔
    ∃ M : ℕ, 0 < M ∧ ∀ F : Set ℕ, eligible M F →
      ∃ x ∈ F, ∃ y ∈ F, x < y ∧ ∀ i, ∃ t : ℕ, t+x ∈ A i ∧ t+y ∈ A i := by
  simp only [eligible_iff]
  exact joint_iff A

theorem sample_cost (M K : ℕ) (hm : 0 < M) :
    let passes := fun (A : Set ℕ) (P : Set (Set ℕ)) =>
      ∀ F ∈ P, ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A
    let gap := fun (m : ℕ) (A : Set ℕ) =>
      ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+(m:ℤ)
    (∃ P : ℕ → Set (Set ℕ),
      (∀ i, ∀ F ∈ P i, F.Finite ∧ 2 ≤ F.ncard ∧ F.ncard ≤ K) ∧
      (∀ i, ∀ A, passes A (P i) → HasBoundedGaps (D_A A)) ∧
      ∀ A, (∀ l : ℕ, ∃ n : ℕ, ∀ N ≥ n, ∀ z : ℕ, l * (A ∩ Ico z (z+N)).ncard ≤ N) →
        gap M A → (∀ k < M, ¬gap k A) → ∃ i, passes A (P i)) ↔ 2*M ≤ K :=
  sharp M K hm

theorem covers_all (M : ℕ) (hm : 0 < M) :
    (∀ A : Set ℕ, (∀ z : ℤ, ∃ s ∈ D_A A, z ≤ s ∧ s < z+(M:ℤ)) →
      ∀ F : Set ℕ, eligible M F →
        ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A) ∧
    (∀ A : Set ℕ, (∀ F : Set ℕ, eligible M F →
        ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A) →
      HasBoundedGaps (D_A A)) := by
  simp only [eligible_iff]
  exact ⟨fun A => digit_accepts A,digit_succeeds hm⟩

theorem no_bound (K : ℕ) :
    ∃ A : Set ℕ, BanachZero A ∧
      (∀ F : Set ℕ, eligible 2 F →
        ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A) ∧
      ¬∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+(K:ℤ) := by
  obtain ⟨A,hz,h,hn⟩ := arbitrary_gap K
  exact ⟨A,hz,fun F hf => h F ((eligible_iff _ _).mp hf).1,hn⟩

theorem catalogue : BanachZero C ∧
    ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x+z=2*y → x=y := by
  rw [C_eq]
  exact ⟨sparse (Subset.refl _),no_three (Subset.refl _)⟩

end
end Erdos332.Probe

#print axioms Erdos332.Probe.small_test
#print axioms Erdos332.Probe.accepts
#print axioms Erdos332.Probe.add_pair
#print axioms Erdos332.Probe.grow
#print axioms Erdos332.Probe.succeeds
#print axioms Erdos332.Probe.characterize
#print axioms Erdos332.Probe.big
#print axioms Erdos332.Probe.jump
#print axioms Erdos332.Probe.wide
#print axioms Erdos332.Probe.above
#print axioms Erdos332.Probe.no_sum
#print axioms Erdos332.Probe.far
#print axioms Erdos332.Probe.length_in
#print axioms Erdos332.Probe.costly
#print axioms Erdos332.Probe.thin_zero
#print axioms Erdos332.Probe.uniform
#print axioms Erdos332.Probe.recovers
#print axioms Erdos332.Probe.no_run_bound
#print axioms Erdos332.Probe.least
#print axioms Erdos332.Probe.single
#print axioms Erdos332.Probe.glue
#print axioms Erdos332.Probe.diagonalize
#print axioms Erdos332.Probe.pair_digit
#print axioms Erdos332.Probe.jump_digits
#print axioms Erdos332.Probe.together_digits
#print axioms Erdos332.Probe.digit_grow
#print axioms Erdos332.Probe.digit_finite
#print axioms Erdos332.Probe.digit_accepts
#print axioms Erdos332.Probe.digit_succeeds
#print axioms Erdos332.Probe.digit_iff
#print axioms Erdos332.Probe.joint_iff
#print axioms Erdos332.Probe.arbitrary_gap
#print axioms Erdos332.Probe.digits_of_fan
#print axioms Erdos332.Probe.fan_of_digits
#print axioms Erdos332.Probe.C_eq
#print axioms Erdos332.Probe.eligible_iff
#print axioms Erdos332.Probe.sharp
#print axioms Erdos332.Probe.full_answer
#print axioms Erdos332.Probe.erdos_332
#print axioms Erdos332.Probe.all_collections
#print axioms Erdos332.Probe.sample_cost
#print axioms Erdos332.Probe.covers_all
#print axioms Erdos332.Probe.no_bound
#print axioms Erdos332.Probe.catalogue
