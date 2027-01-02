import RayExact

/-! Scale selection and the small approximation condition. -/
noncomputable section
namespace Erdos332.Rays
open Set
open scoped Classical
set_option autoImplicit false

theorem scale {δ : ℝ} {M : ℕ} (hm : 1 ≤ M) (hd : 0 < δ)
    (ht : δ*(M:ℝ)^2 < 1) :
    ∃ m : ℕ, M ≤ m ∧ 1 ≤ δ*(m:ℝ)^2 ∧ δ*(m:ℝ)^2 ≤ 4 := by
  have hex : ∃ t : ℕ, 1 ≤ δ*(t:ℝ)^2 := by
    obtain ⟨t,htt⟩ := exists_nat_gt (1/δ)
    have hl := (div_lt_iff₀ hd).mp htt
    have ht0 : (0:ℝ) < t := (by positivity : 0 < 1/δ).trans htt
    have ht1 : (1:ℝ) ≤ t := by
      exact_mod_cast (show 1 ≤ t by exact_mod_cast ht0)
    refine ⟨t,?_⟩
    nlinarith only [hl, mul_le_mul_of_nonneg_left ht1
      (show 0 ≤ (t:ℝ)*δ by positivity)]
  let m := Nat.find hex
  have hl : 1 ≤ δ*(m:ℝ)^2 := Nat.find_spec hex
  have hM : M < m := by
    by_contra! h
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m)
      (show (m:ℝ) ≤ M by exact_mod_cast h) 2) hd.le
    linarith only [ht,hl,he]
  have h2 : (m:ℝ) ≤ 2*((↑(m-1)):ℝ) := by
    exact_mod_cast (show m ≤ 2*(m-1) by omega)
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m) h2 2) hd.le
  have h3 : δ*((↑(m-1)):ℝ)^2 < 1 := lt_of_not_ge <| Nat.find_min hex (show m-1 < m by omega)
  exact ⟨m,hM.le,hl,by linarith only [he,h3]⟩

/-- Arbitrarily small *nonzero* normalized errors, on arbitrarily late denominators. -/
def small (α : ℝ) : Prop :=
  ∀ (Q : ℕ) (e : ℝ), 0 < e → ∃ p q : ℕ, Q ≤ q ∧
    0 < |α*q-p| ∧ (q:ℝ)*|α*q-p| < e

theorem select {α C : ℝ} (ha : small α) (Q : ℕ) (hc : 0 < C) :
    ∃ p q : ℕ, Q ≤ q ∧ 1 ≤ q ∧ 0 < |α*q-p| ∧
       ((q:ℝ)*|α*q-p|)*C < 1 := by
  obtain ⟨p,q,hq,hl,hu⟩ := ha (Q+1) (1/C) (by positivity)
  exact ⟨p,q,by omega,by omega,hl,(lt_div_iff₀ hc).mp hu⟩

theorem both {A : Set ℕ} {B : Table}
    (hs : ∀ h : ℕ, 0 < h → ∃ (r m : ℕ) (u v : ℝ),
      0 ≤ u ∧ u ≤ v ∧ 1 ≤ (v-u)*(m:ℝ)^2 ∧ (v-u)*(m:ℝ)^2 ≤ 4 ∧
      32*h ≤ m ∧ (∀ t : ℕ, 1 ≤ t → t ≤ h*m → mark B r u t ∈ A) ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ h*m → mark B r v t ∈ A) ∧
      ((∃ a : ℕ, u = a) ∨ ∃ a : ℕ, v = a)) : anchored A B := by
  intro h hh
  obtain ⟨r,m,u,v,h₁,h₂,h₃,h₄,h₅,x,y,z⟩ := hs h hh
  exact ⟨r,m,u,v,∅,∅,h₁,h₂,h₃,h₄,by simpa using h₅,
    fun t a b _ => x t a b,fun t a b _ => y t a b,z⟩

end Erdos332.Rays
