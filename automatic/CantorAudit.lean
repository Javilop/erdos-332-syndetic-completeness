import CantorExact
import Brown332

/-!
# Expanded targets for the digit test

The main signature takes any list satisfying the two elementary recurrences.
It spells out all quantifiers of the membership condition, all widths
and infinitude of the representing pairs.
-/

namespace Erdos332.CantorAudit
open Cantor

theorem digits (f : ℕ → ℕ) (h0 : f 0 = 0)
    (he : ∀ i, f (2*i) = 3*f i) (ho : ∀ i, f (2*i+1) = 3*f i + 1) : f = e := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · rw [hz,h0,e_zero]
    have prev := ih (n/2) (by omega)
    have h : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
    rcases h with h | h
    · exact (congrArg f h).trans ((he _).trans (by rw [prev, ← e_even]; exact congrArg e h.symm))
    · exact (congrArg f h).trans ((ho _).trans (by rw [prev, ← e_odd]; exact congrArg e h.symm))

theorem main (f : ℕ → ℕ) (h0 : f 0 = 0)
    (he : ∀ i, f (2*i) = 3*f i) (ho : ∀ i, f (2*i+1) = 3*f i + 1)
    (k W : ℕ) (hk : 0 < k) :
    (∀ A : Set ℕ,
      (∀ L : ℕ, ∃ t : ℕ, ∀ n : ℕ, n + k ≤ L →
         ∃ j : ℕ, n ≤ j ∧ j < n + k ∧ t + f j ∈ A) →
      ∀ z : ℤ, ∃ d : ℤ,
        Set.Infinite {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ) - p.2 = d} ∧
        z ≤ d ∧ d < z + W) ↔ 1 + 3 * f (k-1) ≤ W := by
  rw [digits f h0 he ho]
  exact exact_width k W hk

theorem extremal (k : ℕ) (hk : 0 < k) :
    ∃ B : Set ℕ, B ⊆ Set.range e ∧
      (∀ n : ℕ, ∃ j : ℕ, n ≤ j ∧ j < n + k ∧ e j ∈ B) ∧
      Hits B k ∧ ¬ Width B (3 * e (k-1)) := attained k hk

theorem full_list (w : ℕ → ℕ) (M : ℕ) (hp : ∀ i, 0 < w i)
    (hd : ∀ i, 2 * w i ≤ w (i+1)) (hM : 0 < M) :
    (∀ z : ℤ, ∃ d ∈ D_A (Brown.FS w), z ≤ d ∧ d < z + M) ↔
      (∀ n, w n ≤ 2 * (∑ i ∈ Finset.range n, w i) + M) :=
  Brown.exact_criterion hp hd hM

#print axioms digits
#print axioms main
#print axioms extremal
#print axioms full_list

end Erdos332.CantorAudit
