import OvGrid

/-! A cyclic mask with two excluded colors out of 129.
For each fixed sample row, sixteen spaced translations of the missing
positions are disjoint. This controls every consecutive square. -/
namespace Erdos332.Overlap.Cycle
open Finset
noncomputable section
set_option autoImplicit false

def far (x y : ℕ) : Prop :=
  (x+64)%129=y%129 ∨ (x+65)%129=y%129

instance (x y : ℕ) : Decidable (far x y) := by unfold far; infer_instance

def miss (x y : ℕ) : ℕ := if far x y then 1 else 0

def ok (x y : ℕ) : ℕ := if far x y then 0 else 1

theorem only_one (x y : ℕ) :
    (∑ l ∈ range 16, miss (x+2*l) y) ≤ 1 := by
  by_cases h : ∃ l < 16, far (x+2*l) y
  · obtain ⟨l,hl,e⟩ := h
    rw [sum_eq_single_of_mem l (mem_range.mpr hl)]
    · simp [miss,e]
    · intro a ha ne
      have := mem_range.mp ha
      unfold miss
      rw [ite_eq_right]
      unfold far at *
      omega
  · push Not at h
    have e : ∀ l ∈ range 16, miss (x+2*l) y = 0 := by
      intro l hl
      exact ite_eq_right (h l (mem_range.mp hl))
    rw [sum_eq_zero e]
    omega

theorem align (N a r : ℕ) (hn : 0 < N) : (a+r*N)/N = a/N + r := by
  rw [Nat.add_mul_div_right _ _ hn]

theorem short (N a b : ℕ) (hn : 0 < N) (hab : a ≤ b + 32*N) (hba : b ≤ a + 32*N) :
    ¬ far (a/N) (b/N) := by
  have p : a/N ≤ (b+32*N)/N := Nat.div_le_div_right hab
  have q : b/N ≤ (a+32*N)/N := Nat.div_le_div_right hba
  rw [align _ _ _ hn] at p q
  unfold far
  omega

theorem copy (N x s k l : ℕ) (hn : 0 < N) (hl : l < 16) :
    (∑ j ∈ range k, miss x ((s+j)/N)) ≤
      ∑ j ∈ range (k+32*N), miss (x+2*l) ((s+j)/N) := by
  let f := fun j => miss (x+2*l) ((s+j)/N)
  let a := 2*l*N
  have e : ∀ j, miss x ((s+j)/N) = f (a+j) := by
    intro j
    unfold f a
    rw [show s + (2*l*N+j) = (s+j) + 2*l*N by omega,align _ _ _ hn]
    unfold miss far
    split_ifs <;> omega
  rw [sum_congr rfl fun j _ => e j]
  have ha : a ≤ 32*N := Nat.mul_le_mul_right _ (by omega)
  calc
    _ ≤ ∑ j ∈ range (a+k), f j := by rw [sum_range_add];omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)

theorem row (N s k i : ℕ) (hn : 0 < N) (hi : i < k) :
    7*k ≤ 8*∑ j ∈ range k, ok ((s+i)/N) ((s+j)/N) := by
  let x := (s+i)/N
  let p := ∑ j ∈ range k, miss x ((s+j)/N)
  have he : p + (∑ j ∈ range k, ok ((s+i)/N) ((s+j)/N)) = k := by
    unfold p x
    rw [← sum_add_distrib]
    trans ∑ _ ∈ range k, 1
    · exact sum_congr rfl fun _ _ => by unfold ok miss;split <;> rfl
    · simp
  by_cases hk : k ≤ 32*N
  · have ez : p = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have := mem_range.mp hj
      exact ite_eq_right (short N _ _ hn (by omega) (by omega))
    omega
  · have agg : (∑ _ ∈ range 16, p) ≤ ∑ _ ∈ range (k+32*N), 1 := by
      refine le_trans (sum_le_sum fun l hl => copy N x s k l hn (mem_range.mp hl)) ?_
      rw [sum_comm]
      exact sum_le_sum fun j _ => only_one x _
    simp only [sum_const,card_range,smul_eq_mul,mul_one] at agg
    omega

end
end Erdos332.Overlap.Cycle
