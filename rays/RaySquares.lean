import RayScale

/-! Quadratic sequences as a second class of inputs. -/
noncomputable section
namespace Erdos332.Rays
open Set
open scoped Classical
set_option autoImplicit false

def squares (α : ℝ) : Set ℕ :=
  (range fun n : ℕ => n^2) ∪ (range fun n : ℕ => ⌈(α*(n:ℝ))^2⌉₊)

def base : Table := fun _ t => t^2-t

theorem base_value {x : ℝ} (h : 1 ≤ x) (t : ℕ) :
    mark base 0 (x-1) t = ⌈x*(t:ℝ)^2⌉₊ := by
  have eq : x*(t:ℝ)^2 = (x-1)*(t:ℝ)^2 + (↑(t^2):ℝ) := by push_cast; ring
  have h₁ : t ≤ t^2 := by nlinarith
  unfold mark base
  rw [Nat.sub_add_cancel h₁,eq,Nat.ceil_add_natCast (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _)),add_comm]

theorem near_square {α : ℝ} (ha : small α) (ha1 : 1 ≤ α) {M : ℕ} (hm : 1 ≤ M) :
    ∃ p q : ℕ, 1 ≤ (p:ℝ)^2 ∧ 1 ≤ (α*(q:ℝ))^2 ∧
       0 < |(α*(q:ℝ))^2-(p:ℝ)^2| ∧ |(α*(q:ℝ))^2-(p:ℝ)^2| * (M:ℝ)^2 < 1 := by
  have hm1 : (1:ℝ) ≤ M := by exact_mod_cast hm
  obtain ⟨p,q,hq,_,he,hu⟩ := select ha 2 (show 0 < (2*α+1)*(M:ℝ)^2 by positivity)
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have ha2 : (2:ℝ) ≤ α*q := by nlinarith
  have ht : |α*q-p| < 1 := by
    have hg : (1:ℝ) ≤ (2*α+1)*(M:ℝ)^2 := by
      exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hm1)
    have hG := mul_le_mul_of_nonneg_left hg
      (show 0 ≤ (q:ℝ)*|α*q-p| by positivity)
    nlinarith only [hu,hG,mul_le_mul_of_nonneg_right hq2 he.le,he]
  have hp : (1:ℝ) ≤ p := by linarith [(abs_lt.mp ht).2]
  have hplus : α*q+p ≤ (q:ℝ)*(2*α+1) := by linarith [(abs_lt.mp ht).1]
  have heq : |(α*(q:ℝ))^2-(p:ℝ)^2| = |α*q-p| * (α*q+p) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ α*q+p by linarith),mul_comm]
  refine ⟨p,q,one_le_pow₀ hp,one_le_pow₀ (by linarith),?_,?_⟩
  · rw [heq]
    exact mul_pos he (by linarith)
  · rw [heq]
    have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hplus he.le) (sq_nonneg (M:ℝ))
    linarith only [hu,a]

theorem squares_pass {α : ℝ} (ha : small α) (ha1 : 1 ≤ α) :
    anchored (squares α) base := by
  apply both
  intro h hh
  let M := 32*h
  have hM : 1 ≤ M := by unfold M; omega
  obtain ⟨p,q,hp,hq,he,hu⟩ := near_square ha ha1 hM
  obtain ⟨m,hm,hl,hr⟩ := scale hM he hu
  have pm : ∀ t : ℕ, 1 ≤ t → t ≤ h*m → mark base 0 ((p:ℝ)^2-1) t ∈ squares α := by
    intro t _ _
    rw [base_value hp,← mul_pow,← Nat.cast_mul,← Nat.cast_pow,Nat.ceil_natCast]
    exact Or.inl ⟨p*t,rfl⟩
  have qm : ∀ t : ℕ, 1 ≤ t → t ≤ h*m → mark base 0 ((α*q)^2-1) t ∈ squares α := by
    intro t _ _
    rw [base_value hq,← mul_pow,mul_assoc,← Nat.cast_mul]
    exact Or.inr ⟨q*t,rfl⟩
  have hz : ∃ a : ℕ, (p:ℝ)^2-1 = a := by
    have h₁ : 1 ≤ p^2 := by exact_mod_cast hp
    exact ⟨p^2-1, by rw [Nat.cast_sub h₁]; push_cast; rfl⟩
  rcases le_total ((p:ℝ)^2) ((α*q)^2) with h'|h'
  · rw [abs_of_nonneg (sub_nonneg.mpr h')] at hl hr
    exact ⟨0,m,_,_,sub_nonneg.mpr hp,sub_le_sub (h') (le_refl 1),
      by simpa only [sub_sub_sub_cancel_right] using hl,
      by simpa only [sub_sub_sub_cancel_right] using hr,hm,pm,qm,Or.inl hz⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr h'),neg_sub] at hl hr
    exact ⟨0,m,_,_,sub_nonneg.mpr hq,sub_le_sub (h') (le_refl 1),
      by simpa only [sub_sub_sub_cancel_right] using hl,
      by simpa only [sub_sub_sub_cancel_right] using hr,hm,qm,pm,Or.inr hz⟩

theorem squares_full {α : ℝ} (ha : small α) (ha1 : 1 ≤ α) :
    D_A (squares α) = univ := all (squares_pass ha ha1)

end Erdos332.Rays
