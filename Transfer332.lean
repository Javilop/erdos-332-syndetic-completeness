import Witness332

/-! Any subset of the triangular witness and its right translate is still
of zero upper Banach density and cannot support the progression criterion. -/

namespace Erdos332.Rise.Separation

open Set

lemma transfer_models {A B : Set ℕ}
    (h : ∀ x ∈ B, ∃ y ∈ A, y ≤ x ∧ x ≤ y+1)
    (hs : Reference.sufficientCondition B) : Reference.sufficientCondition A := by
  obtain ⟨g,C,P,⟨hg,hc,hp,hq,hcop,hL,hR,htp,htq,ht,ha⟩,htest⟩ := hs
  refine ⟨g,C+1,P,⟨hg,by omega,hp,hq,hcop,hL,hR,htp,htq,ht,?_⟩,htest⟩
  intro n u hu
  obtain ⟨x,hx,hclose⟩ := ha n u hu
  obtain ⟨y,hy,hl,hr⟩ := h x hx
  obtain ⟨h₁,h₂⟩ := abs_le.mp hclose
  exact ⟨y,hy,abs_le.mpr (by omega)⟩

theorem excluded_near {B : Set ℕ}
    (h : ∀ x ∈ B, ∃ y ∈ exampleSet, y ≤ x ∧ x ≤ y+1) :
    ¬ Reference.sufficientCondition B :=
  fun hs => excluded (transfer_models h hs)

lemma transfer_sparse {A B : Set ℕ}
    (h : ∀ x ∈ B, ∃ y ∈ A, y ≤ x ∧ x ≤ y+1)
    (ha : BanachZero A) : BanachZero B := by
  intro K
  obtain ⟨L,hL⟩ := ha (2*K)
  refine ⟨L,fun N hN z => ?_⟩
  let I := A ∩ Ico z (z+N)
  let J := A ∩ Ico (z-1) (z-1+N)
  have fI : I.Finite := (finite_Ico _ _).inter_of_right _
  have fJ : J.Finite := (finite_Ico _ _).inter_of_right _
  have hs : B ∩ Ico z (z+N) ⊆ I ∪ Nat.succ '' J := by
    rintro x ⟨hx,hl,hr⟩
    obtain ⟨y,hy,hl',hr'⟩ := h x hx
    by_cases he : y = x
    · exact Or.inl ⟨he ▸ hy,hl,hr⟩
    · exact Or.inr ⟨y,⟨hy,by omega,by omega⟩,by omega⟩
  have hc := (Set.ncard_le_ncard hs (fI.union (fJ.image _))).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_image_le fJ) _))
  apply (Nat.mul_le_mul_left K hc).trans
  have hi : 2*K*I.ncard ≤ N := hL N hN z
  have hj : 2*K*J.ncard ≤ N := hL N hN (z-1)
  rw [Nat.mul_add]
  rw [Nat.mul_assoc] at hi hj
  omega

theorem sparse_near {B : Set ℕ}
    (h : ∀ x ∈ B, ∃ y ∈ exampleSet, y ≤ x ∧ x ≤ y+1) :
    BanachZero B :=
  transfer_sparse h concrete_witness.2.2.2.1

end Erdos332.Rise.Separation
