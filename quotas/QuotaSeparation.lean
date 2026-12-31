import QuotaPalette

/-! A fixed family with every finite width, and a sharp failure at one half. -/
namespace Erdos332.Quota
set_option autoImplicit false

def leastAt (A : Set ℕ) (n : ℕ) : Prop :=
  exactWidth A n ∧ ∀ k < n, ¬exactWidth A k

theorem interval_width (A : Set ℕ) {z m : ℕ} (h : missing A = Set.Ico z (z+m)) :
    leastAt A (m+1) := by
  constructor
  · apply (unsigned (Nat.succ_pos m)).mpr
    intro x hx
    by_cases hz : x ∈ Set.Ico z (z+m)
    · refine ⟨x+m,?_,by omega,by omega⟩
      by_contra hn
      have ht : x+m ∈ missing A := ⟨by omega,hn⟩
      rw [h] at ht
      have := hz.1
      have := ht.2
      omega
    refine ⟨x,?_,le_rfl,by omega⟩
    by_contra hn
    exact hz (h ▸ (show x ∈ missing A from ⟨hx,hn⟩))
  intro k hk he
  obtain ⟨d,hd,hl,hr⟩ := he (z : ℤ)
  have ht : d.toNat ∈ Set.Ico z (z+m) := ⟨by omega,by omega⟩
  rw [← h] at ht
  exact ht.2 (by rwa [show (d.toNat : ℤ) = d by omega])

theorem palette_range {e : ℕ → ℕ} (he : emitter e palette) (m : ℕ) :
    ∃ A, A ⊆ Set.range e ∧ majority e A ∧
      (∀ j, hits (e ⁻¹' A) (4*j) = 3*j) ∧ leastAt A (m+1) := by
  obtain ⟨z,hz,h⟩ := full_run (Nat.succ_pos m) 0
  have hp : positive (Set.Ico z (z+m)) := fun _ h => lt_of_lt_of_le hz h.1
  have hi : independent palette (Set.Ico z (z+m)) := by
    intro x y hexy hx hy
    exact hexy.2.2 ((h x hx.1 (lt_trans hx.2 (by omega))).trans
      (h y hy.1 (lt_trans hy.2 (by omega))).symm)
  obtain ⟨A,hs,hm,hc,hn⟩ := (graph_range he palette_available hp).mp hi
  exact ⟨A,hs,hm,hc,interval_width _ hn⟩

theorem palette_example (g : ℕ → ℕ) :
    ∃ e, emitter e palette ∧ (∀ i, g i ≤ e i) ∧
      (∀ A, majority e A → HasBoundedGaps (D_A A)) ∧
      ∀ m : ℕ, ∃ A, A ⊆ Set.range e ∧ majority e A ∧
        (∀ j, hits (e ⁻¹' A) (4*j) = 3*j) ∧ leastAt A (m+1) := by
  have h : ∃ x y, palette x y := ⟨1,palette_available 1 (by decide)⟩
  obtain ⟨e,he,hg⟩ := make_emitter h (fun _ _ h => ⟨h.1,h.2.1⟩) g
  exact ⟨e,he,hg,(graph_criterion he).mp palette_controls,palette_range he⟩

theorem half_failure {e : ℕ → ℕ} {G : Graph} (he : emitter e G) :
    ∃ A, A ⊆ Set.range e ∧ (∀ j, hits (e ⁻¹' A) (2*j) = j) ∧
      ¬HasBoundedGaps (D_A A) := by
  let B : Set ℕ := {i | i%2 = 0}
  refine ⟨e '' B,Set.image_subset_range _ _,?_,?_⟩
  · rw [Set.preimage_image_eq _ he.inc.injective]
    intro j
    induction j with
    | zero => simp [hits]
    | succ j ih =>
      have h1 : 2*j ∈ B := by show 2*j%2 = 0; omega
      have h2 : 2*j+1 ∉ B := by show ¬(2*j+1)%2 = 0; omega
      rw [show 2*(j+1) = 2*j+1+1 by omega,hits_succ,hits_succ,
        ite_eq_left h1,ite_eq_right h2,ih,Nat.add_zero]
  rintro ⟨m,hm,hw⟩
  obtain ⟨d,hd,hlo,_⟩ := (unsigned hm).mp hw 1 (by decide)
  obtain ⟨i,hi,_⟩ := isolated he (by omega : 0 < d) hd
  change (2*i+1)%2 = 0 at hi
  omega

end Erdos332.Quota
