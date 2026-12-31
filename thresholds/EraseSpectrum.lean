import EraseIsolate

/-! The entire spectrum occurs at zero upper Banach density. From size two on, D is always the full set of integers. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

variable {T : Set ℕ} {k l p q : ℕ}

theorem shape_in (ht : thick T) (n : ℕ) :
    ∃ X : Finset ℕ, X.card = n ∧ ∀ x ∈ X, ∀ y ∈ X, x < y → y-x ∈ T := by
  induction n with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨X,hx,h⟩ := ih
    obtain ⟨z,hz,hh⟩ := ht (X.sup id + 1) (Nat.succ_pos _)
    let w := z + X.sup id
    have hu (x : ℕ) (h' : x ∈ X) : x ≤ X.sup id := le_sup (f := id) h'
    have hw : w ∉ X := by
      intro a
      have := hu w a
      unfold w at this
      omega
    refine ⟨insert w X,by rw [card_insert_of_notMem hw,hx],?_⟩
    intro x h1 y h2 hl
    have hy : y ≤ w := by
      rcases mem_insert.mp h2 with h'|h'
      · exact h'.le
      exact le_trans (hu y h') (Nat.le_add_left _ _)
    have hxx := (mem_insert.mp h1).resolve_left (by omega)
    rcases mem_insert.mp h2 with h'|h'
    · have := hu _ hxx
      rw [h']
      unfold w
      exact hh _ (by omega) (by omega)
    exact h _ hxx _ h' hl

theorem model_lower (h : allowed k l) : rankAtLeast (model k) l := by
  intro T _ ht
  obtain ⟨X,hx,hh⟩ := shape_in (far_thick ht l) l
  have ha : admissible X :=
    Or.inl (fun x h1 y h2 hxy => le_trans hx.le (hh x h1 y h2 hxy).2)
  have hc : clique T (X.sup id) X := by
    intro x h1 y h2 hxy
    exact ⟨le_trans (Nat.sub_le _ _) (le_sup (f := id) h2),(hh x h1 y h2 hxy).1⟩
  refine ⟨X.sup id,fun u => ?_⟩
  obtain ⟨v,_,hv⟩ := copies ha (k := k) (by rwa [hx]) u
  exact ⟨_,hv,translate_clique hc v,by rw [translate_card,hx]⟩

theorem model_positive (h : allowed k 2) (d : ℕ) : (d : ℤ) ∈ D_A (model k) := by
  apply (mem_iff _ _).mpr
  intro u
  have hcard : ({0,d} : Finset ℕ).card ≤ 2 := by
    have := card_insert_le 0 ({d} : Finset ℕ)
    simpa using this
  have hk : allowed k ({0,d} : Finset ℕ).card :=
    h.imp_left (le_trans hcard)
  obtain ⟨v,_,hv⟩ := copies (Or.inr hcard) hk u
  have h1 := hv (v+d) (mem_image.mpr ⟨d,by simp,rfl⟩)
  have h2 := hv v (mem_image.mpr ⟨0,by simp,by simp⟩)
  exact ⟨_,_,h1.1,h2.1,h1.2,h2.2,by omega⟩

theorem model_full (h : allowed k 2) : D_A (model k) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro d
  by_cases hn : 0 ≤ d
  · rw [← Int.toNat_of_nonneg hn]
    exact model_positive h _
  rw [show d = -(((-d).toNat : ℕ) : ℤ) by omega]
  exact symmetry _ (model_positive h _)

theorem model_exact (hk : 0 < k) (hq : 0 < q) :
    attainable (model k) p q ↔ q ≤ k*p := by
  rw [exact_threshold _ _ hq]
  constructor
  · intro h
    exact le_of_not_gt (fun hl => model_upper hk (h k hl))
  intro h i hi
  apply model_lower
  left
  by_contra hn
  have := Nat.mul_le_mul_right p (show k ≤ i by omega)
  omega

theorem model_zero : attainable (model 0) 0 1 :=
  (at_zero _).mpr fun _ => model_lower (Or.inr rfl)

end Erdos332.Quota.Erase
