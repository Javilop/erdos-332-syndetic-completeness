import OvIslands

/-! Every odd positive distance suffices. The two Gram matrices need not coincide. -/
namespace Erdos332.Overlap
open Finset
noncomputable section
set_option autoImplicit false

def zebra : Row := fun i d => if d=0 ∨ d=i+1 then 1 else 0
def stripe : Row := fun i d => if d=0 then (if i%2=0 then 1 else -1) else 0

theorem zebra_dot (H i j : ℕ) (hi : i < H) :
    dot (H+1) (zebra i) (zebra j) = 1 + (if i=j then 1 else 0) := by
  have ez : ∀ n : ℕ, zebra i n * zebra j n =
      (if 0=n then (1:ℝ) else 0) + (if i+1=n then (if i=j then (1:ℝ) else 0) else 0) := by
    intro n
    unfold zebra
    split_ifs <;> first | norm_num; done | omega
  simp only [dot,ez,sum_add_distrib]
  simp [hi]

theorem stripe_dot (H i j : ℕ) :
    dot (H+1) (stripe i) (stripe j) = (if i%2=j%2 then 1 else -1) := by
  have ez : ∀ n : ℕ, stripe i n * stripe j n =
      if 0=n then (if i%2=j%2 then (1:ℝ) else -1) else 0 := by
    intro n
    unfold stripe
    split_ifs <;> first | norm_num; done | omega
  simp [dot,ez]

theorem zebra_energy {s k H : ℕ} (h : s+k ≤ H) :
    en (H+1) (seg zebra s k) = (k:ℝ)^2 + k := by
  unfold en
  rw [seg_dot]
  have hi : ∀ i ∈ range k, (∑ j ∈ range k, dot (H+1) (zebra (s+i)) (zebra (s+j))) =
      (k:ℝ)+1 := by
    intro i hi
    have hh := mem_range.mp hi
    simp [zebra_dot H (s+i) _ (show s+i < H by omega),sum_add_distrib,hi]
  rw [sum_congr rfl hi]
  simp
  ring

theorem stripe_alt (s k : ℕ) :
    seg stripe s k 0 =
      if k%2=0 then 0 else if s%2=0 then 1 else -1 := by
  induction k with
  | zero => simp [seg]
  | succ k ih =>
    rw [seg_add,seg_one,Pi.add_apply,ih]
    simp only [stripe,ite_true]
    split_ifs <;> first | norm_num; done | omega

theorem stripe_energy {k : ℕ} (H s : ℕ) (hk : 0 < k) :
    en (H+1) (seg stripe s k) ≤ (k:ℝ) := by
  have ez : ∀ d : ℕ, seg stripe s k d * seg stripe s k d =
      if 0=d then seg stripe s k 0 * seg stripe s k 0 else 0 := by
    intro d
    by_cases h : d=0
    · simp [h]
    · simp [h,Ne.symm h,seg,stripe]
  have pos : (1:ℝ) ≤ k := by exact_mod_cast hk
  simp only [en,dot,ez,sum_ite_eq,mem_range,Nat.zero_lt_succ,ite_true,stripe_alt]
  split_ifs <;> norm_num <;> linarith

theorem odd_coverage {A : Set ℕ} (h : ∀ d : ℕ, d%2=1 → (d:ℤ) ∈ D_A A) :
    passes A 2 := by
  intro H _
  let f (d : ℕ) := if d%2=1 then 2 else 0
  have hp : ∀ d, 0 < d → d < H → 0 < f d → (d:ℤ) ∈ D_A A := by
    intro d _ _ hd
    apply h
    unfold f at hd
    split at hd <;> omega
  obtain ⟨F,hs,hf⟩ := realize f hp
  refine ⟨H+1,zebra,stripe,⟨?_,F,hs,1,1,by norm_num,by norm_num,?_⟩,?_⟩
  · intro s k hk hs
    rw [zebra_energy hs]
    linarith only [stripe_energy H s hk]
  · intro i j hij hj
    rw [zebra_dot H i j (by omega),stripe_dot]
    by_cases he : i=j
    · subst j
      norm_num
    · rw [ite_eq_right he,hf (j-i) (by omega) (by omega)]
      unfold f
      split_ifs <;> first | norm_num; done | omega
  · intro i hi
    rw [en,zebra_dot H i i hi]
    norm_num

end
end Erdos332.Overlap
