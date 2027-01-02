import OvThreshold

/-! The cost-one endpoint and the first transition. -/
namespace Erdos332.Overlap
open Finset
noncomputable section
set_option autoImplicit false

theorem first_jump {A : Set ℕ} {b : ℝ} (h : test A b) (hb : b < 3/2)
    (d : ℕ) (hd : 0 < d) : (d:ℤ) ∈ D_A A := by
  by_contra he
  let p : ℕ → ℕ := fun i => i*d
  have hp : packing A p 2 := by
    intro i j hi hj
    have e₁ : i=0 := by omega
    have e₂ : j=1 := by omega
    simpa [e₁,e₂,p] using And.intro hd he
  have hh := trace_bound h hp
  norm_num at hh
  linarith

theorem cost_one (A : Set ℕ) : test A 1 ↔ ∀ d : ℕ, 0 < d → (d:ℤ) ∈ D_A A :=
  ⟨fun h => first_jump h (by norm_num),fun h => test_of_passes (full h)⟩

def same : Row := fun i d => if d=0 then (1:ℝ) else stripe i (d-1)

theorem same_dot (i j : ℕ) :
    dot 2 (same i) (same j) = 1 + (if i%2=j%2 then 1 else -1) := by
  have h := stripe_dot 0 i j
  simp only [dot,zero_add,sum_range_one] at h
  simp [same,dot,sum_range_succ,h]

theorem even_coverage {A : Set ℕ} (h : ∀ d : ℕ, 0 < d → d%2=0 → (d:ℤ) ∈ D_A A) :
    test A 2 := by
  apply test_of_passes
  intro H _
  let f (d : ℕ) := if d%2=0 then 2 else 0
  have hp : ∀ d, 0 < d → d < H → 0 < f d → (d:ℤ) ∈ D_A A := by
    intro d hd _ hf
    apply h d hd
    unfold f at hf
    split at hf <;> omega
  obtain ⟨F,hs,hf⟩ := realize f hp
  let v : Row := fun _ _ => 0
  refine ⟨2,same,v,⟨?_,F,hs,1,2,by norm_num,by norm_num,?_⟩,?_⟩
  · intro s k _ _
    simp [en,dot,sum_range_succ,v,seg,same,pow_two]
    exact mul_self_nonneg _
  · intro i j hij hj
    rw [same_dot]
    have hz : dot 2 (v i) (v j) = 0 := by simp [dot,v]
    rw [hz,sub_zero]
    by_cases he : i=j
    · subst j; norm_num
    · rw [ite_eq_right he,hf (j-i) (by omega) (by omega)]
      unfold f
      split_ifs <;> first | norm_num; done | omega
  · intro i _
    rw [en,same_dot]
    norm_num

end
end Erdos332.Overlap
