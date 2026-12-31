import WallRange

/-! Public statements for the quantitative limit of two-hit tests.
P is an arbitrary family of finite samples, not a description of A. -/
namespace Erdos332.Probe
open Set Erdos332.Patch
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- Each rule tests all its samples. Allow unrestricted sizes and positions,
no common bound for the different rules, and even a ternary promise. -/
theorem inevitable {M : ℕ} (hm : 2 ≤ M)
    (P : ℕ → Set (Set ℕ)) (hf : ∀ i, ∀ F ∈ P i, F.Finite)
    (cover : ∀ A ⊆ C, bound M A → (∀ k < M, ¬bound k A) →
      ∃ i, ∀ F ∈ P i, ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A) :
    ∃ i R, ∀ L > R, ∃ A ⊆ C, bound (L+1) A ∧ (∀ k < L+1, ¬bound k A) ∧
      ∀ F ∈ P i, ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A := by
  obtain ⟨i,R,h⟩ := one_rule_unbounded hm P hf
    (fun A ha => cover A ha.1 ha.2.1 ha.2.2)
  refine ⟨i,R,?_⟩
  intro L hl
  obtain ⟨A,he,hp⟩ := h L hl
  exact ⟨A,he.1,he.2.1,he.2.2,hp⟩

/-- Requiring a finite bound per rule is compatible with full coverage
of exact width M if and only if M is one. -/
theorem quantitative_limit (M : ℕ) (hm : 0 < M) :
    (∃ P : ℕ → Set (Set ℕ), ∃ B : ℕ → ℕ,
      (∀ i, finiteTests (P i)) ∧ (∀ i, ∀ A, two A (P i) → bound (B i) A) ∧
      (∀ A, exactInput M A → ∃ i, two A (P i))) ↔ M = 1 :=
  uniform_boundary M hm

/-- Every proposed bound has an exact test on P. If it fails, one can
miss the proposed bound by exactly one, with a sparse witness. -/
theorem exact_value {P : Set (Set ℕ)} (hf : finiteTests P) (B : ℕ) :
    ((∀ A, two A P → bound B A) ↔
      ∀ n : ℕ, 0 < n → fixedSpan P (Ico n (n+B))) ∧
    ((∃ A, two A P ∧ BanachZero A ∧ bound (B+1) A ∧ ∀ k < B+1, ¬bound k A) ↔
      ¬certificate P B) :=
  ⟨best_uniform_bound hf B, spectrum hf B⟩

/-- Having some uniform bound depends only on the samples of size two. -/
theorem pair_test {P : Set (Set ℕ)} (hf : finiteTests P) :
    (∃ B, 0 < B ∧ ∀ A, two A P → bound B A) ↔
    ∃ b : ℕ, 0 < b ∧ ∀ n ≥ b, ∃ d ∈ Ico n (n+b),
      0 < d ∧ ∀ N : ℕ, ∃ a > N, ({a,a+d} : Set ℕ) ∈ P :=
  uniform_iff_pairs hf

/-- The factor 2 and subtractive constant are sharp. -/
theorem range_bounds {P : Set (Set ℕ)} (hf : finiteTests P) (b : ℕ) (hb : 0 < b) :
    ((∀ A, two A P → bound b A) → pairCheck P b) ∧
    (pairCheck P b → ∀ A, two A P → bound (2*b-1) A) :=
  ⟨fun h => pair_lower hb ((best_uniform_bound hf b).mp h),
   fun h => certifies (pair_upper hb h)⟩

/-- Keep exactly the same two-point samples while varying the optimal bound. -/
theorem full_range (b q : ℕ) (hb : 0 < b) (lo : b ≤ q) (hi : q ≤ 2*b-1) :
    (∀ d, latePair (ladder b q) d ↔ 2*b-1 ≤ d) ∧
    (∀ k, pairCheck (ladder b q) k ↔ b ≤ k) ∧
    (∀ A, two A (ladder b q) → bound q A) ∧
      ∃ A, two A (ladder b q) ∧ BanachZero A ∧ bound q A ∧ ∀ k < q, ¬bound k A :=
  all_values hb lo hi

end
end Erdos332.Probe

#print axioms Erdos332.Probe.no_short_run
#print axioms Erdos332.Probe.cofinite_range
#print axioms Erdos332.Probe.one_rule_unbounded
#print axioms Erdos332.Probe.no_quantitative_menu
#print axioms Erdos332.Probe.certifies
#print axioms Erdos332.Probe.certificate_counter
#print axioms Erdos332.Probe.best_uniform_bound
#print axioms Erdos332.Probe.two_only
#print axioms Erdos332.Probe.pair_lower
#print axioms Erdos332.Probe.pair_upper
#print axioms Erdos332.Probe.uniform_iff_pairs
#print axioms Erdos332.Probe.ladder_finite
#print axioms Erdos332.Probe.ladder_pairs
#print axioms Erdos332.Probe.ladder_threshold
#print axioms Erdos332.Probe.ladder_pass
#print axioms Erdos332.Probe.ladder_miss
#print axioms Erdos332.Probe.all_values
#print axioms Erdos332.Probe.realize_avoided
#print axioms Erdos332.Probe.forbidden_criterion
#print axioms Erdos332.Probe.spectrum
#print axioms Erdos332.Probe.uniform_boundary
#print axioms Erdos332.Probe.inevitable
#print axioms Erdos332.Probe.quantitative_limit
#print axioms Erdos332.Probe.exact_value
#print axioms Erdos332.Probe.pair_test
#print axioms Erdos332.Probe.range_bounds
#print axioms Erdos332.Probe.full_range
