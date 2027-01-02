import OvTrace
import OvSharp
import OvOdd

/-! With a trace cap the same obstruction holds, including at the endpoint. -/
namespace Erdos332.Overlap
open Finset
noncomputable section
set_option autoImplicit false

theorem trace_bound {A : Set ℕ} {b : ℝ} {n : ℕ} {p : ℕ → ℕ}
    (h : test A b) (hp : packing A p n) : n*(2-b) ≤ 1 := by
  by_contra! hh
  have hn : (0:ℝ) < n := by
    by_contra! h₀
    have := le_antisymm h₀ (Nat.cast_nonneg n)
    rw [this] at hh
    norm_num at hh
  have hb : b < 2-1/(n:ℝ) := by
    rw [lt_sub_comm,div_lt_iff₀ hn]
    linarith
  let c := (b + (2-1/(n:ℝ)))/2
  have hc : b < c := by unfold c; linarith
  have hd : c < 2-1/(n:ℝ) := by unfold c; linarith
  rw [lt_sub_comm,div_lt_iff₀ hn] at hd
  linarith only [hd,packing_bound (spread h hc) hp]

theorem trace_lower {A : Set ℕ} {b : ℝ} (h : test A b) : 1 ≤ b := by
  by_contra! hb
  have bad := lower A (spread h (show b < (b+1)/2 by linarith))
  linarith

theorem extreme {A : Set ℕ} {b : ℝ}
    (h : test A b) (hp : ∀ n : ℕ, ∃ p : ℕ → ℕ, packing A p n) : 2 ≤ b := by
  by_contra! hb
  have bad := infinite_cost (spread h (show b < (b+2)/2 by linarith)) hp
  linarith

theorem sharp_odd {A : Set ℕ} (h : ∀ d : ℕ, d%2=1 → (d:ℤ) ∈ D_A A)
    (miss : ∀ k : ℕ, 0 < k → (2*(k:ℤ)) ∉ D_A A) :
    test A 2 ∧ ∀ b : ℝ, test A b → 2 ≤ b := by
  refine ⟨test_of_passes (odd_coverage h),fun _ h' => extreme h' ?_⟩
  intro n
  refine ⟨fun i => 2*i,?_⟩
  intro i j hi _
  change 2*i < 2*j ∧ ((↑(2*j):ℤ)- ↑(2*i) : ℤ) ∉ D_A A
  refine ⟨by omega,?_⟩
  rw [show (↑(2*j):ℤ)- ↑(2*i) = 2*((j-i:ℕ):ℤ) by omega]
  exact miss (j-i) (by omega)

end
end Erdos332.Overlap
