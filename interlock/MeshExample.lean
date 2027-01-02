import MeshSharp

/-! No emptiness issue. Every allowed root surplus is realizable.
Any allowed child surpluses fit even at the smallest parent span. -/
namespace Erdos332.Interlock
set_option autoImplicit false
open Set

theorem always_fit (k i : ℕ) :
    2*(baseline k i + slack (i-2)) + (k+2) ≤ baseline k (i+2) := by
  have := nominal k i
  have := nominal_lb k i
  rw [baseline.eq_3]
  omega

theorem make_row (k i a t : ℕ) (ok : t ≤ slack (i-2)) :
    ∃ X, Row k i X a (a + baseline k i + t) := by
  induction i using Nat.strong_induction_on generalizing a t with
  | ind i ih =>
    match i with
    | 0 =>
      have : t=0 := by unfold slack at ok; omega
      subst t
      exact ⟨_,Row.first a⟩
    | 1 =>
      have : t=0 := by unfold slack at ok; omega
      subst t
      exact ⟨_,Row.second a⟩
    | i+2 =>
      let c := a + baseline k (i+2) + t - baseline k i
      obtain ⟨X,x⟩ := ih i (by omega) a 0 (Nat.zero_le _)
      obtain ⟨Y,y⟩ := ih i (by omega) c 0 (Nat.zero_le _)
      have := always_fit k i
      have eq : c + baseline k i + 0 = a+baseline k (i+2)+t := by unfold c; omega
      rw [eq] at y
      simp only [Nat.add_sub_cancel] at ok
      exact ⟨_,Row.node x y (by unfold c; omega) (by omega) (by omega)⟩

theorem make_pair (k i N g : ℕ) :
    ∃ A : Set ℕ, A.Finite ∧ Visit k A N i g ∧ (∀ t ∈ A, N ≤ t) ∧
      (g=0 ∨ k+2 ≤ g → Spaced A (k+2)) := by
  obtain ⟨Y,y⟩ := make_row k (i+1) N 0 (Nat.zero_le _)
  obtain ⟨X,x⟩ := make_row k i (N + baseline k (i+1) + g) 0 (Nat.zero_le _)
  refine ⟨X ∪ Y,x.spec.1.union y.spec.1,
    ⟨X,Y,_,_,_,_,x,y,subset_union_left,subset_union_right,le_rfl,rfl⟩,
    ?_,fun h => x.packet y (by omega)⟩
  rintro t (ht | ht)
  · have := x.spec.2.1.2 t ht
    omega
  · exact (y.spec.2.1.2 t ht).1

end Erdos332.Interlock
