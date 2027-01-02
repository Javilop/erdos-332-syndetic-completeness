import Exact

/-! Independent expansions of the two sampling sets, the signed recurrence
relation, the cross pairs, the height cutoff and the exact dichotomy. -/
namespace Erdos332
open Exact
open scoped Classical
noncomputable section
set_option autoImplicit false

example (A : Set ℕ) :
    erdos_332.answer A → HasBoundedGaps (D_A A) := erdos_332 A

example (A : Set ℕ) :
    erdos_332.answer A ↔ ∃ c α β : ℝ, 1 < c ∧ c < 2 ∧ 0 < α ∧ Irrational α ∧
      ∃ U : ℝ, ∀ t : ℝ, U ≤ t →
        ((∃ i : ℤ, t = i) ∨ ∃ j : ℤ, t = β + j*α) → ⌈t^c⌉₊ ∈ A := Iff.rfl

example {c α : ℝ} (h1 : 1 < c) (h2 : c < 2) (ha : 0 < α) (hi : Irrational α)
    (β : ℝ) (d : ℤ) (N : ℝ) :
    ∃ i j : ℤ, N ≤ (i:ℝ) ∧ N ≤ β + j*α ∧
      (⌈(i:ℝ)^c⌉₊:ℤ) - ⌈(β+j*α)^c⌉₊ = d := late h1 h2 ha hi β d N

example {c α β : ℝ} {A : Set ℕ} (h1 : 1 < c) (h2 : c < 2) (ha : 0 < α) (hi : Irrational α)
    (h : ∃ U : ℝ, ∀ t : ℝ, U ≤ t →
      ((∃ i : ℤ, t = i) ∨ ∃ j : ℤ, t = β + j*α) → ⌈t^c⌉₊ ∈ A) :
    {d : ℤ | Set.Infinite { (a,b) : ℕ × ℕ | a ∈ A ∧ b ∈ A ∧ (a:ℤ) - b = d }} =
      Set.univ := all_lags h1 h2 ha hi h

example {c α : ℝ} (β : ℝ) (h1 : 1 < c) (h2 : c < 2) (ha : 0 < α) :
    D_A {a : ℕ | ∃ t : ℝ, 1 ≤ t ∧
      ((∃ i : ℤ, t = i) ∨ ∃ j : ℤ, t = β+j*α) ∧ a = ⌈t^c⌉₊} =
      if Irrational α then Set.univ else {0} := dichotomy β h1 h2 ha

example {c : ℝ} (β : ℝ) (h1 : 1 < c) (r : ℚ) :
    D_A {a : ℕ | ∃ t : ℝ, 1 ≤ t ∧
      ((∃ i : ℤ, t = i) ∨ ∃ j : ℤ, t = β+j*(r:ℝ)) ∧ a = ⌈t^c⌉₊} =
      {0} := powers_zero β h1 r

example {c α : ℝ} (β : ℝ) (h1 : 1 < c) (h2 : c < 2)
    (ha : 0 < α) (hi : Irrational α) :
    D_A (Curve.Sequence c α β) = Set.univ := powers_univ β h1 h2 ha hi

example (k : ℕ) (c h x : ℝ) (hh : 0 ≤ h) (hx : 1 ≤ x) :
    ∃ z ∈ Set.Icc x (x+k*h), diff h c k x = h^k * coeff c k * z^(c-k) :=
      diff_value k c h x hh hx

example {x y : ℝ} {d : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : (⌈x⌉₊:ℤ) - ⌈y⌉₊ ≠ d) :
    ∃ z : ℤ, |x - z| ≤ |x-y-d| := round_failure hx hy h

end
end Erdos332

#print axioms Erdos332.Exact.coeff_ne
#print axioms Erdos332.Exact.diff_deriv
#print axioms Erdos332.Exact.diff_value
#print axioms Erdos332.Exact.Near.sub
#print axioms Erdos332.Exact.Near.impossible
#print axioms Erdos332.Exact.round_failure
#print axioms Erdos332.Exact.diff_near
#print axioms Erdos332.Exact.force
#print axioms Erdos332.Exact.pick
#print axioms Erdos332.Exact.grows
#print axioms Erdos332.Exact.secant
#print axioms Erdos332.Exact.powered
#print axioms Erdos332.Exact.clock
#print axioms Erdos332.Exact.controlled
#print axioms Erdos332.Exact.normalize
#print axioms Erdos332.Exact.drift
#print axioms Erdos332.Exact.Clock.incr
#print axioms Erdos332.Exact.Clock.ratio
#print axioms Erdos332.Exact.Clock.pt
#print axioms Erdos332.Exact.Clock.pair
#print axioms Erdos332.Exact.tune
#print axioms Erdos332.Exact.limit_diff
#print axioms Erdos332.Exact.late
#print axioms Erdos332.Exact.all_lags
#print axioms Erdos332.Exact.powers_univ
#print axioms Erdos332.Exact.powers_zero
#print axioms Erdos332.Exact.dichotomy
#print axioms Erdos332.Exact.erdos_332
