import OvMean
import OvIslands

/-! Optimal finite packing obstruction below cost two. -/
namespace Erdos332.Overlap
open Finset
noncomputable section
set_option autoImplicit false

theorem squeeze {n L P : ℕ} {b E w : ℝ} (hn : 0 < n) (hl : 0 < L)
    (h₁ : (L:ℝ)^2 ≤ E) (h₂ : n*(E-2*P*L*b) ≤ w)
    (h₃ : 2*n*L*w ≤ L*((n:ℝ)^2*E + (L:ℝ)^2*((n:ℝ)^2*(b-1)+n))) :
    (L:ℝ)*(n*(2-b)-1) ≤ 4*n*P*b := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n:ℝ)*L^2 by positivity)
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ (n:ℝ)^2*L by positivity),
    mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ 2*n*L by positivity)]

theorem for_each_length {A : Set ℕ} {b : ℝ} {n P : ℕ} {p : ℕ → ℕ}
    (h : passes A b) (hp : packing A p n) (hn : 0 < n) (hP : ∀ i < n, p i ≤ P)
    (L : ℕ) (hl : 0 < L) :
    (L:ℝ)*(n*(2-b)-1) ≤ 4*n*P*b := by
  obtain ⟨N,hN⟩ := clear_at hp
  let H := N+L+P
  obtain ⟨m,u,v,hf,he⟩ := h H (by unfold H; omega)
  have lh : L+P ≤ H := by unfold H; omega
  have hb : 0 ≤ b := le_trans zero_le_one (lower A h)
  have hh : (L:ℝ)^2 ≤ en m (seg u 0 L) := by
    linarith only [hf.1 0 L hl (by omega), en_nonneg m (seg v 0 L)]
  apply squeeze hn hl hh (mean_lower lh hP hb he)
  rw [mul_sum]
  have bd : ∀ t ∈ range L, 2*n*L*dot m (seg u 0 L) (comb p n u t) ≤
      (n:ℝ)^2*en m (seg u 0 L)+(L:ℝ)^2*((n:ℝ)^2*(b-1)+n) := by
    intro t ht
    have ht' := mem_range.mp ht
    have hm := hf.packed hp hN (by unfold H;omega) he t
      (fun j hj => by have := hP j hj;omega)
    exact (weighted m _ _ n L).trans (add_le_add (by rfl)
      (mul_le_mul_of_nonneg_left hm (sq_nonneg _)))
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum bd

theorem packing_bound {A : Set ℕ} {b : ℝ} {n : ℕ} {p : ℕ → ℕ}
    (h : passes A b) (hp : packing A p n) : n*(2-b) ≤ 1 := by
  by_cases hn : n=0
  · simp [hn]
  let P := (range n).sup p
  have hP : ∀ i < n, p i ≤ P := fun i hi => le_sup (f:=p) (mem_range.mpr hi)
  by_contra! hbad
  have hd : 0 < n*(2-b)-1 := sub_pos.mpr hbad
  obtain ⟨L,hL⟩ := exists_nat_gt (4*n*P*b/(n*(2-b)-1))
  have hb : 0 ≤ b := le_trans zero_le_one (lower A h)
  have hl : 0 < L := by
    have ht : (0:ℝ) < L := lt_of_le_of_lt (by positivity) hL
    exact_mod_cast ht
  exact (not_lt_of_ge (for_each_length h hp (by omega) hP L hl)) ((div_lt_iff₀ hd).mp hL)

theorem infinite_cost {A : Set ℕ} {b : ℝ} (h : passes A b)
    (hp : ∀ n : ℕ, ∃ p : ℕ → ℕ, packing A p n) : 2 ≤ b := by
  by_contra! hh
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(2-b))
  obtain ⟨p,hp⟩ := hp n
  exact (not_lt_of_ge (packing_bound h hp)) ((div_lt_iff₀ (by linarith : 0 < 2-b)).mp hn)

end
end Erdos332.Overlap
