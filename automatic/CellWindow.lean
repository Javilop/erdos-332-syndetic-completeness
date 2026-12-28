import Criterion

/-!
# Transferring recurrent differences through translated cells

A different translation is allowed for each finite prefix of the cell indices.
The two representatives used in a difference must share that translation.
-/

namespace Erdos332.CellWindow

open Set

/-- Each prefix of the specified cells has a common nonnegative translate
in which every specified cell meets `A`. -/
def Covers (A G : Set ℕ) (M : ℕ) : Prop :=
  ∀ L : ℕ, 0 < L → ∃ t : ℕ, ∀ j ∈ G, j < L →
    ∃ a ∈ A, t + j * M ≤ a ∧ a < t + j * M + M

/-- A fixed width that works in every tail also works for recurrent differences. -/
theorem recurrent {A : Set ℕ} {W : ℕ}
    (h : ∀ (N : ℕ) (z : ℤ), window A W N z) :
    ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z + W := by
  intro z
  by_contra hn
  have small : ∀ d ∈ Ico z (z + (W : ℤ)), (witnesses A d).Finite := by
    intro d hd
    by_contra hi
    exact hn ⟨d, hi, hd.1, hd.2⟩
  obtain ⟨B,hB⟩ := (((finite_Ico z (z + (W : ℤ))).biUnion small).image Prod.fst).bddAbove
  obtain ⟨a,b,ha,hb,ha',_,hl,hu⟩ := h (B + 1) z
  have : a ≤ B := hB ⟨(a,b), mem_biUnion ⟨hl,hu⟩ ⟨ha,hb,rfl⟩, rfl⟩
  omega

/-- The loss in width consists of rounding to a cell boundary and the
variation of the two offsets within their respective cells. -/
theorem transfer {A G : Set ℕ} {C M : ℕ} (hC : 0 < C) (hM : 0 < M)
    (hG : ∀ u : ℤ, ∃ d ∈ D_A G, u ≤ d ∧ d < u + C)
    (h : Covers A G M) :
    0 < (C + 2) * M - 2 ∧
    ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z + (((C + 2) * M - 2 : ℕ) : ℤ) := by
  have hW := Nat.le_mul_of_pos_right (C + 2) hM
  refine ⟨by omega, recurrent ?_⟩
  intro N z
  let w := z + 2 * (M : ℤ) - 2
  let u := w / M
  have hp : (0 : ℤ) < M := by omega
  have eu : (M : ℤ) * u + w % M = w := Int.mul_ediv_add_emod w M
  have r₀ := Int.emod_nonneg w (by omega : (M : ℤ) ≠ 0)
  have r₁ := Int.emod_lt_of_pos w hp
  obtain ⟨d,hd,hl,hr⟩ := hG u
  have dl := Int.mul_le_mul_of_nonneg_left hl hp.le
  have dr := Int.mul_le_mul_of_nonneg_left (show d ≤ u + C - 1 by omega) hp.le
  rw [Int.mul_sub, Int.mul_add, Int.mul_one, Int.mul_comm (M : ℤ) C] at dr
  obtain ⟨i,j,hi,hj,hNi,hNj,e⟩ := (mem_iff G d).mp hd N
  obtain ⟨t,ht⟩ := h (i + j + 1) (by omega)
  obtain ⟨a,ha,al,ar⟩ := ht i hi (by omega)
  obtain ⟨b,hb,bl,br⟩ := ht j hj (by omega)
  have ai := Nat.le_mul_of_pos_right i hM
  have bj := Nat.le_mul_of_pos_right j hM
  have eq : (M : ℤ) * d = (↑(i * M) : ℤ) - ↑(j * M) := by
    rw [← e, Int.mul_sub, Int.natCast_mul, Int.natCast_mul,
      Int.mul_comm (M : ℤ) i, Int.mul_comm (M : ℤ) j]
  have width : (((C + 2) * M - 2 : ℕ) : ℤ) = (C : ℤ) * M + 2 * M - 2 := by
    rw [Int.natCast_sub (by omega), Nat.add_mul, Int.natCast_add,
      Int.natCast_mul, Int.natCast_mul]
    rfl
  unfold w at eu r₀ r₁
  exact ⟨a,b,ha,hb,by omega,by omega,by omega,by omega⟩

#print axioms recurrent
#print axioms transfer

end Erdos332.CellWindow
