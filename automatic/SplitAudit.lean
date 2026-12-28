import SplitUpper
import SplitLower

/-! # Exact two-sided width, with all quantifiers expanded -/
namespace Erdos332.SplitAudit
open Split

theorem digits (f : ℕ → ℕ) (h0 : f 0 = 0)
    (he : ∀ i, f (2*i) = 4*f i) (ho : ∀ i, f (2*i+1) = 4*f i + 1) : f = x := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · rw [hz,h0,zero]
    have prev := ih (n/2) (by omega)
    have h : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
    rcases h with h | h
    · exact (congrArg f h).trans ((he _).trans (by rw [prev, ← even]; exact congrArg x h.symm))
    · exact (congrArg f h).trans ((ho _).trans (by rw [prev, ← odd]; exact congrArg x h.symm))

theorem main (f : ℕ → ℕ) (h0 : f 0 = 0)
    (he : ∀ i, f (2*i) = 4*f i) (ho : ∀ i, f (2*i+1) = 4*f i + 1)
    (W : ℕ) :
    (∀ A : Set ℕ,
      (∀ L : ℕ, ∃ t : ℕ, ∀ i : ℕ, i + 2 ≤ L →
        (t + f i ∈ A ∨ t + f (i+1) ∈ A) ∧
        ∃ b ∈ A, b + 2*f i = t ∨ b + 2*f (i+1) = t) →
      ∀ z : ℤ, ∃ d : ℤ,
        Set.Infinite {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ) - p.2 = d} ∧
        z ≤ d ∧ d < z + W) ↔ 6 ≤ W := by
  rw [digits f h0 he ho]
  constructor
  · intro h
    obtain ⟨d,hd,l,r⟩ := h sample sample_hits 110
    by_contra hl
    exact omitted d l (by omega) hd
  · intro h A hA z
    obtain ⟨d,hd,l,r⟩ := Split.upper hA z
    exact ⟨d,hd,l,by omega⟩

theorem extremal :
    ∃ B : Set ℕ, Hits B ∧ (∀ n, n ∈ B ↔ n+1024 ∈ B) ∧
      (∀ d : ℤ, 110 ≤ d → d ≤ 114 → d ∉ D_A B) ∧ Width B 6 ∧ ¬ Width B 5 := by
  refine ⟨sample,sample_hits,?_,omitted,Split.upper sample_hits,lower⟩
  intro n
  change n%1024 ∈ residues ↔ (n+1024)%1024 ∈ residues
  rw [show (n+1024)%1024=n%1024 by omega]

#print axioms digits
#print axioms main
#print axioms extremal

end Erdos332.SplitAudit
