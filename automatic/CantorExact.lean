import CantorLower
import CantorUpper

namespace Erdos332.Cantor

theorem attained (k : ℕ) (hk : 0 < k) :
    ∃ B : Set ℕ, B ⊆ Set.range e ∧
      (∀ n : ℕ, ∃ j : ℕ, n ≤ j ∧ j < n + k ∧ e j ∈ B) ∧
      Hits B k ∧ ¬ Width B (3 * e (k-1)) := by
  obtain ⟨r,hr,_⟩ := e_scale (2*k) (by omega)
  exact ⟨selection r k, selection_subset r k, selection_runs hk hr, lower hk hr⟩

theorem exact_width (k W : ℕ) (hk : 0 < k) :
    (∀ A : Set ℕ, Hits A k → Width A W) ↔ 1 + 3 * e (k-1) ≤ W := by
  constructor
  · intro h
    obtain ⟨B,_,_,hp,hn⟩ := attained k hk
    by_contra ht
    apply hn
    intro z
    obtain ⟨d,hd,hl,hr⟩ := h B hp z
    exact ⟨d,hd,hl,by omega⟩
  · intro h A hA z
    obtain ⟨d,hd,hl,hr⟩ := upper hk hA z
    exact ⟨d,hd,hl,by omega⟩

/-- An entry test with no recurring differences in the hypothesis. -/
theorem ternary_condition (A : Set ℕ) (h : ∃ k : ℕ, 0 < k ∧ Hits A k) :
    HasBoundedGaps (D_A A) := by
  obtain ⟨k,hk,hp⟩ := h
  exact ⟨1 + 3 * e (k-1),by omega,upper hk hp⟩

#print axioms attained
#print axioms exact_width
#print axioms ternary_condition

end Erdos332.Cantor
