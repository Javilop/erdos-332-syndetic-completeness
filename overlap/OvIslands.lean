import OvSample

/-! Uniform coverage at cost one, regardless of spacing or order of occurrences. -/
namespace Erdos332.Overlap
open Finset
noncomputable section
set_option autoImplicit false

theorem lower (A : Set ℕ) {b : ℝ} (h : passes A b) : 1 ≤ b :=
  floor_cost h (initial A b)

theorem raise {A : Set ℕ} {b c : ℝ} (h : passes A b) (hbc : b ≤ c) :
    passes A c := by
  intro H hH
  obtain ⟨m,u,v,hf,hp⟩ := h H hH
  exact ⟨m,u,v,hf,fun i hi => (hp i hi).trans hbc⟩

theorem full {A : Set ℕ} (h : ∀ d : ℕ, 0 < d → (d:ℤ) ∈ D_A A) :
    passes A 1 := by
  intro H _
  obtain ⟨F,hs,hf⟩ := realize (H:=H) (fun _ => 1) (fun d hd _ _ => h d hd)
  let u : Row := fun _ _ => 1
  let v : Row := fun _ _ => 0
  refine ⟨1,u,v,⟨?_,F,hs,1,1,by norm_num,by norm_num,?_⟩,?_⟩
  · intro s k _ _
    simp [seg,u,v,en,dot,pow_two]
  · intro i j hij hj
    by_cases h : i = j
    · simp [h,dot,u,v]
    · have h₀ : hits F (j-i) = 1 := hf _ (by omega) (by omega)
      simp [dot,u,v,h,h₀]
  · intro i _
    simp [en,dot,u]

theorem islands {A : Set ℕ} (s j : ℕ → ℕ)
    (hs : ∀ n, n ≤ s n) (ha : ∀ n, s n ∈ A)
    (hb : ∀ n, s n + j n ∈ A)
    (hj : ∀ d : ℕ, 0 < d → ∀ N, ∃ n ≥ N, j n = d) : passes A 1 := by
  apply full
  intro d hd
  rw [mem_iff]
  intro N
  obtain ⟨n,hn,he⟩ := hj d hd N
  have h := hs n
  exact ⟨_,_,hb n,ha n,by omega,by omega,by omega⟩

end
end Erdos332.Overlap
