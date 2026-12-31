import PatchBlocks

namespace Erdos332.Patch
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem bounded_words {x : Tape} (h : ∃ k, ∀ n, words (ones x) n ≤ k) :
    x ∈ boundedTest ↔ x ∈ locus := by
  obtain ⟨k,hk⟩ := h
  have he : limited (ones x) (k^2) :=
    ⟨0,fun n _ => (word_bound _ n).trans (Nat.pow_le_pow_left (hk n) _)⟩
  rw [boundedTest_eq]
  exact and_iff_right ⟨_,he⟩

/-- An arbitrary divergent allowance for ordinary aligned words already
recovers every countable union of G-delta sets. The first few levels
are exempt, since they can have an allowance of zero. -/
theorem aligned_hard (g : ℕ → ℕ) (hg : ∀ M, ∃ N, ∀ n ≥ N, M ≤ g n)
    {P : Set Tape} (hp : SigmaThree P) :
    ∃ F : Tape → Tape, Continuous F ∧ F ⁻¹' locus = P ∧ separatedCases P F ∧
      (∃ N, ∀ x n, N ≤ n → words (ones (F x)) n ≤ g n) ∧
      ∀ x, ∃ f p, ones (F x) = stack f p := by
  have ht (M : ℕ) : ∃ N, ∀ n ≥ N, M ≤ g n - 3 := by
    obtain ⟨N,hN⟩ := hg (M+3)
    exact ⟨N,fun n hn => by have := hN n hn; omega⟩
  obtain ⟨F,hF,he,hs,hw,hst⟩ := growing (fun n => g n - 3) ht hp
  obtain ⟨N,hN⟩ := hg 3
  refine ⟨F,hF,he,hs,⟨N,fun x n hn => ?_⟩,hst⟩
  obtain ⟨f,p,eq⟩ := hst x
  have h := hw x n
  rw [eq] at h ⊢
  have := stack_bound f p n
  have := hN n hn
  omega

theorem aligned_impossible (g : ℕ → ℕ) (hg : ∀ M, ∃ N, ∀ n ≥ N, M ≤ g n)
    (Q : Set Tape) (decides : ∀ x, (∃ N, ∀ n ≥ N, words (ones x) n ≤ g n) →
      (x ∈ Q ↔ x ∈ locus)) : ¬ PiThree Q := by
  intro hq
  obtain ⟨F,hF,eq,_,⟨N,hN⟩,_⟩ := aligned_hard g hg sigma_locus
  have he : F ⁻¹' Q = locus := by
    calc F ⁻¹' Q = F ⁻¹' locus := Set.ext fun x => decides _ ⟨N,hN x⟩
         _ = locus := eq
  exact not_pi_locus (he ▸ pi_pullback hq hF)

end
end Erdos332.Patch
