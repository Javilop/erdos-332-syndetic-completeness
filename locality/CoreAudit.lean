import CoreLimit

/-! Public statements. For C, eligible, D_A and HasBoundedGaps see ProbePublic and Criterion. -/
namespace Erdos332.Probe
open Set Erdos332.Patch
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- Which one-shot observations are valid throughout the reference class?
The answer works for every finite F, with no restriction on its positions. -/
theorem single_sample (M : ℕ) (hm : 0 < M) (F : Set ℕ) (hf : F.Finite) :
    let gap := fun (m : ℕ) (A : Set ℕ) =>
      ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+(m:ℤ)
    (∀ A ⊆ C, gap M A → (∀ k < M, ¬gap k A) →
      ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A) ↔
    ∃ d : ℕ, 0 < d ∧ ∀ j < M, ∃ x ∈ F, x+(d+j) ∈ F := by
  dsimp only
  constructor
  · intro h
    obtain ⟨d,hd,hr⟩ := (mandatory hm hf).mp fun A ha =>
      h A ha.1 ha.2.1 ha.2.2
    exact ⟨d,hd,fun j hj => (hr j hj).2⟩
  · rintro ⟨d,hd,hr⟩ A _ h _
    exact has_hit (A:=A) (F:=F) (M:=M) h ⟨d,hd,fun j hj => ⟨by omega,hr j hj⟩⟩

/-- Countably many rules, arbitrary finite samples, no uniform size bound.
Both the choice of rule and the cutoff may depend on the input on the left. -/
theorem quantifier_swap (M : ℕ) (P : ℕ → Set (Set ℕ)) (hf : ∀ i, ∀ F ∈ P i, F.Finite) :
    let gap := fun (m : ℕ) (A : Set ℕ) =>
      ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+(m:ℤ)
    let satisfies := fun (A : Set ℕ) (i R : ℕ) =>
      ∀ F ∈ P i, (∀ d ∈ distances F, R < d) →
        ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A
    (∀ A ⊆ C, gap M A → (∀ k < M, ¬gap k A) → ∃ i R, satisfies A i R) ↔
      ∃ i R, ∀ A : Set ℕ, gap M A → satisfies A i R := by
  dsimp only
  constructor
  · intro h
    have hh : individually M P := by
      intro A ha
      obtain ⟨i,R,hs⟩ := h A ha.1 ha.2.1 ha.2.2
      exact ⟨i,R,fun F hF => hs F hF.1 hF.2⟩
    obtain ⟨i,R,hi⟩ := universal_tail (one_tail P hf hh)
    exact ⟨i,R,fun A ha F hF hs => hi A ha F ⟨hF,hs⟩⟩
  · rintro ⟨i,R,hi⟩ A _ ha _
    exact ⟨i,R,hi A ha⟩

/-- Among sound rules this uniform choice can itself be made sound
after deleting the samples with a short distance. -/
theorem forced_filter (M : ℕ) (P : ℕ → Set (Set ℕ)) (hf : ∀ i, finiteTests (P i))
    (hs : ∀ i, sound (P i)) (h : individually M P) :
    ∃ i R, sound (farPart (P i) R) ∧
      (∀ A, bound M A → two A (farPart (P i) R)) ∧
      (∀ F ∈ farPart (P i) R, run M (distances F)) ∧
      (∀ B, ∃ F ∈ farPart (P i) (R+B), 2*M ≤ F.ncard) :=
  shared_rule P hf hs h

/-- The budget remains optimal with an input-dependent spacing cutoff,
even for a promised input from the ternary catalogue. -/
theorem cost_with_cutoffs (M K : ℕ) (hm : 0 < M) :
    (∃ P : ℕ → Set (Set ℕ),
      (∀ i, ∀ F ∈ P i, F.Finite ∧ 2 ≤ F.ncard ∧ F.ncard ≤ K) ∧
      (∀ i, ∀ A, two A (P i) → HasBoundedGaps (D_A A)) ∧
      (∀ A, exactInput M A → ∃ i R, two A (farPart (P i) R))) ↔ 2*M ≤ K :=
  stringent M K hm

/-- The point test at M = 2 succeeds even though the entire prescribed
run is absent, including occurrences with multiplicity one. -/
theorem only_outer_pair (K : ℕ) :
    ∃ L ≥ K, 2 ≤ L ∧ ∃ A ⊆ C, bound (L+1) A ∧ (∀ j < L+1, ¬bound j A) ∧
      (¬∀ F : Set ℕ, eligible 1 F → hit A F) ∧
      (∀ F : Set ℕ, eligible 2 F → hit A F) ∧
      (∀ a ∈ A, ∀ b ∈ A, a < b → b-a < L ∨ 2*L ≤ b-a) ∧
      eligible 2 {0,L,2*L+1} ∧ hit A {0,L,2*L+1} ∧
      ∀ t : ℕ, ∀ x ∈ tri L, ∀ y ∈ tri L, x < y → t+x ∈ A → t+y ∈ A → x = 0 ∧ y = 2*L+1 := by
  let k := K+2
  obtain ⟨A,he,h1,h2,h3,hh,ho,hp⟩ := escape k (by unfold k; omega)
  have := (edge_info k).2.2
  refine ⟨edge k,by unfold k at *; omega,by unfold k at *; omega,A,he.1,he.2.1,he.2.2,
    ?_,fun F hF => h2 F ((eligible_iff _ _).mp hF).1,ho,h3,hh,hp⟩
  exact fun h => h1 (fun F hF => h F ((eligible_iff _ _).mpr hF))


/-- If every failure on a finite input is certified by some finite prefix,
a countable list of sound conditions misses even an input with D(A) = ℤ. -/
theorem finite_obstruction (P : ℕ → Set ℕ → Prop)
    (hs : ∀ i A, A ⊆ C → P i A → HasBoundedGaps (D_A A))
    (hf : ∀ i, ∀ F ⊆ C, F.Finite → ¬P i F →
      ∃ R : ℕ, ∀ A ⊆ C, (∀ x ≤ R, x ∈ A ↔ x ∈ F) → ¬P i A) :
    ∃ A ⊆ C, (∀ z : ℤ, z ∈ D_A A) ∧ ∀ i, ¬P i A :=
  finite_limit P hs hf

end
end Erdos332.Probe

#print axioms Erdos332.Probe.finite_room
#print axioms Erdos332.Probe.slot_exists
#print axioms Erdos332.Probe.build_slots
#print axioms Erdos332.Probe.exact_slots
#print axioms Erdos332.Probe.controlled
#print axioms Erdos332.Probe.realize_omissions
#print axioms Erdos332.Probe.witness_length
#print axioms Erdos332.Probe.has_hit
#print axioms Erdos332.Probe.finite_lengths
#print axioms Erdos332.Probe.mandatory
#print axioms Erdos332.Probe.chooseStage
#print axioms Erdos332.Probe.placeAll
#print axioms Erdos332.Probe.eventual
#print axioms Erdos332.Probe.one_tail
#print axioms Erdos332.Probe.universal_tail
#print axioms Erdos332.Probe.collapse
#print axioms Erdos332.Probe.finite_far
#print axioms Erdos332.Probe.sound_far
#print axioms Erdos332.Probe.high_cost
#print axioms Erdos332.Probe.edge_info
#print axioms Erdos332.Probe.tri_ok
#print axioms Erdos332.Probe.passes_two
#print axioms Erdos332.Probe.escape
#print axioms Erdos332.Probe.zero_far
#print axioms Erdos332.Probe.shared_rule
#print axioms Erdos332.Probe.stringent
#print axioms Erdos332.Probe.sharp_rule
#print axioms Erdos332.Probe.finite_bad
#print axioms Erdos332.Probe.augment_mono
#print axioms Erdos332.Probe.finite_limit
#print axioms Erdos332.Probe.single_sample
#print axioms Erdos332.Probe.quantifier_swap
#print axioms Erdos332.Probe.forced_filter
#print axioms Erdos332.Probe.cost_with_cutoffs
#print axioms Erdos332.Probe.only_outer_pair
#print axioms Erdos332.Probe.finite_obstruction
