import TailHoles

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! The lower bound on anchored tests holds even with the promise
that the input contains arbitrarily long intervals and D(A) = ℤ. -/

variable {k : ℕ}

def broad (P : Set Tape) :=
  ∀ U : Set Tape, sigmaTwo U → ∃ f : Tape → Tape, Continuous f ∧ f ⁻¹' P = U ∧
    ∀ a, thick (points (f a)) ∧ D_A (points (f a)) = Set.univ

theorem all_between (P : Set Tape)
    (hu : ∀ a, (∃ t, ∀ R ≥ t, inspect (points a) 1 R) → a ∈ P)
    (hl : ∀ a ∈ P, stable (points a)) : broad P := by
  intro U hU
  obtain ⟨f,hf,he⟩ := reduce_fin hU
  refine ⟨(fun a => tape (punched a)) ∘ f,punched_cont.comp hf,?_,?_⟩
  · ext a
    change tape (punched (f a)) ∈ P ↔ a ∈ U
    rw [← he]
    constructor
    · intro h
      have hh := hl _ h
      rw [points_tape] at hh
      exact forced hh
    intro h
    apply hu
    rw [points_tape]
    exact stopped h
  intro a
  simp only [Function.comp_apply,points_tape]
  exact ⟨padded _, full_differences (padded _)⟩

theorem anchored_complete (hk : 0 < k) :
    sigmaTwo {a | ∃ t, ∀ R ≥ t, inspect (points a) k R} ∧
      broad {a | ∃ t, ∀ R ≥ t, inspect (points a) k R} := by
  refine ⟨anchored_upper _,all_between _ ?_ (fun _ h => ⟨k,h⟩)⟩
  rintro a ⟨t,ht⟩
  exact ⟨t,fun r hr => deeper (ht r hr) hk⟩

theorem eventual_complete :
    sigmaTwo {a | eventual (points a)} ∧ broad {a | eventual (points a)} := by
  have he : {a | eventual (points a)} = {a | ∃ t, ∀ R ≥ t, inspect (points a) 2 R} := by
    ext a
    simp only [Set.mem_ofPred_eq,eventual,two]
  rw [he]
  exact anchored_complete (by decide)

theorem stable_complete :
    sigmaTwo {a | stable (points a)} ∧ broad {a | stable (points a)} :=
  ⟨stable_upper,all_between _ (fun _ h => ⟨1,h⟩) (fun _ h => h)⟩

theorem early_lower (A : Set ℕ) {R : ℕ} (h : pass A R) :
    tolerance A R ≤ allowance (obstruction A R) := by
  have ht : trim A R ⊆ A := fun _ p => p.2
  have he : firstMiss A R (obstruction A R) := by
    classical
    exact Nat.find_spec _
  have hm : obstruction (trim A R) R ≤ obstruction A R := by
    classical
    exact Nat.find_min' (miss_exists (trim A R) R)
      ⟨he.1,he.2.imp_right (fun hn hs => hn (stripe_more ht hs))⟩
  exact le_trans h (allot_mono hm)

theorem original_density {A : Set ℕ} (h : lowerAbove A 2) :
    ∃ t, ∀ R ≥ t, pass A R ∧ tolerance A R ≤ allowance (obstruction A R) := by
  obtain ⟨t,ht⟩ := fixed_mass h
  exact ⟨t, fun R hr => let hp := (two A R).mp (ht R hr); ⟨hp,early_lower A hp⟩⟩

end Erdos332.Quota.Law.Fixed.Inspection.Tail
