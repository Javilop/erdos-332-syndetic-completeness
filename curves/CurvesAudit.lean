import Curves

/-! Expanded checks of the clock fit, both limiting regimes, and the exact
signed conclusion for the family of rounded powers. -/
namespace Erdos332
open Curve
noncomputable section
set_option autoImplicit false

example (A : Set ℕ) :
    erdos_332.answer A → HasBoundedGaps (D_A A) := erdos_332 A

example (A : Set ℕ) :
    erdos_332.answer A ↔ ∃ B : ℕ, 0 < B ∧ ∀ H : ℝ, 1 ≤ H → ∀ N : ℕ,
    ∃ (F : ℝ → ℝ) (t α v : ℝ) (r : ℚ),
      0 < α ∧ H ≤ v ∧ 32*v ≤ r.den ∧ |α - r| < 1 / (r.den : ℝ)^2 ∧
      Flat F (t-1) (t + r.den*α + 1) v H ∧
      (∀ k : ℤ, (k:ℝ) ∈ Set.Icc (t-1) (t + r.den*α + 1) → Hit A B N F k) ∧
      ∀ j : ℕ, j < r.den → Hit A B N F (t + j*α) := Iff.rfl

example (A : Set ℕ) (B N : ℕ) (F : ℝ → ℝ) (x : ℝ) :
    Hit A B N F x ↔ ∃ a : ℕ, a ∈ A ∧ N ≤ a ∧ F x ≤ a ∧ (a:ℝ) ≤ F x + B := Iff.rfl

example (f : ℝ → ℝ) (l u v H : ℝ) :
    Flat f l u v H ↔ ∀ x ∈ Set.Icc l u, ∀ y ∈ Set.Icc l u,
      H * |f x - f y - v*(x-y)| ≤ v * |x-y| := Iff.rfl

example {A : Set ℕ} {B : ℕ} (h : Fits A B) (N : ℕ) (d : ℝ) :
    ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ N ≤ a ∧ N ≤ b ∧
      |(a:ℝ)-b-d| < (B:ℝ) + 1/2 := find_pair h N d

example {A : Set ℕ} {B : ℕ} (h : Fits A B) :
    ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z + ((2*B:ℕ):ℤ) := fits_width h

example {A : Set ℕ} {B : ℕ} {f g w : ℝ → ℝ} {α β : ℝ}
    (a : ∀ x : ℝ, 1 ≤ x → HasDerivAt f (g x) x)
    (b : ∀ x : ℝ, 1 ≤ x → HasDerivAt g (w x) x)
    (s : ∀ M : ℝ, ∃ U : ℝ, ∀ t : ℝ, U ≤ t → M ≤ g t)
    (p : ∀ e : ℝ, 0 < e → ∃ U : ℝ, ∀ x : ℝ, U ≤ x → |w x| ≤ e)
    (l : 0 < α) (hi : Irrational α)
    (h : ∃ u : ℝ, ∀ t : ℝ, u ≤ t →
      ((∃ i : ℤ, t = i) ∨ ∃ j : ℤ, t = β + j*α) →
      ∃ y ∈ A, f t ≤ y ∧ (y:ℝ) ≤ f t + B) :
    Fits A B := curved_fit (g := g) (w := w) (β := β) (f := f) ⟨a,b,s,p⟩ h l hi

example {A : Set ℕ} {B : ℕ} {f g w : ℝ → ℝ} {α β : ℝ}
    (b : 0 < B) (l : 0 < α) (smooth : Smooth f g w) (left : Covers A B f α β)
    (right : ∀ u : ℝ, ∃ N : ℕ, ∀ a ∈ A, N ≤ a → ∃ t : ℝ,
      u ≤ t ∧ Times α β t ∧ f t ≤ a ∧ (a:ℝ) ≤ f t + B) :
    HasBoundedGaps (D_A A) ↔ Irrational α := curved_iff b l smooth left right

example {A : Set ℕ} {B : ℕ} {f : ℝ → ℝ} {β : ℝ} {d : ℤ}
    (r : ℚ) (steep : Steep f) (h : Only A B f r β) (hd : d ∈ D_A A) :
    d ≤ (B:ℤ) := rational_obstruction r steep h hd

example {c α : ℝ} (β : ℝ) (hc : 1 < c) (hu : c < 2) (ha : 0 < α) :
    HasBoundedGaps (D_A {a : ℕ | ∃ x : ℝ, 1 ≤ x ∧
      ((∃ i : ℤ, x = i) ∨ ∃ j : ℤ, x = β + j*α) ∧ a = ⌈x^c⌉₊}) ↔ Irrational α :=
  shifted_powers β hc hu ha

example {c α : ℝ} (β : ℝ) (hc : 1 < c) (hu : c < 2) (ha : 0 < α) (hi : Irrational α) :
    ∀ z : ℤ, ∃ d ∈ D_A (Curve.Sequence c α β), z ≤ d ∧ d < z + ((2:ℕ):ℤ) :=
  shifted_width_two β hc hu ha hi

example {k : ℕ} {c α : ℝ} (hk : 0 < k) (hc : 1 < c) (hu : c < 2)
    (ha : 0 < α) (hi : Irrational α) (β : ℝ) :
    Fits ((fun x => k*x) '' Curve.Sequence c α β) k := scaled_fit hk hc hu ha hi β

example (W : ℕ) :
    ∃ B > 0, ∃ A : Set ℕ, Fits A B ∧ ¬ Wide A W := no_fixed_width W

example {α : ℝ} (r : ℚ) (h : |α - r| < 1 / (r.den : ℝ)^2) (t : ℝ) :
    ∃ j : ℕ, j < r.den ∧ ∃ k : ℤ, |(k:ℝ) - (t + j*α)| * r.den < 2 := cover r h t

example {c : ℝ} (hc : 1 < c) (hu : c < 2) :
    Slow (fun x : ℝ => x^c) := power_slow hc hu

end
end Erdos332

#print axioms Erdos332.Curve.residue
#print axioms Erdos332.Curve.large
#print axioms Erdos332.Curve.cover
#print axioms Erdos332.Curve.find_pair
#print axioms Erdos332.Curve.in_tail
#print axioms Erdos332.Curve.fits_width
#print axioms Erdos332.Curve.erdos_332
#print axioms Erdos332.Curve.first_time
#print axioms Erdos332.Curve.samples_fit
#print axioms Erdos332.Curve.samples_width
#print axioms Erdos332.Curve.midpoint
#print axioms Erdos332.Curve.flat_of_band
#print axioms Erdos332.Curve.slow_of_curvature
#print axioms Erdos332.Curve.power_bound
#print axioms Erdos332.Curve.power_fast
#print axioms Erdos332.Curve.power_bend
#print axioms Erdos332.Curve.power_slow
#print axioms Erdos332.Curve.power_width
#print axioms Erdos332.Curve.next_integer
#print axioms Erdos332.Curve.lattice
#print axioms Erdos332.Curve.separated
#print axioms Erdos332.Curve.rational_obstruction
#print axioms Erdos332.Curve.exact_slope
#print axioms Erdos332.Curve.steep_of_growing
#print axioms Erdos332.Curve.power_steep
#print axioms Erdos332.Curve.power_classification
#print axioms Erdos332.Curve.rounded
#print axioms Erdos332.Curve.standard_samples
#print axioms Erdos332.Curve.standard_only
#print axioms Erdos332.Curve.shifted_powers
#print axioms Erdos332.Curve.shifted_width_two
#print axioms Erdos332.Curve.slow_mul
#print axioms Erdos332.Curve.scale_samples
#print axioms Erdos332.Curve.scaled_fit
#print axioms Erdos332.Curve.scale_lower
#print axioms Erdos332.Curve.no_fixed_width
#print axioms Erdos332.Curve.smooth_slow
#print axioms Erdos332.Curve.smooth_steep
#print axioms Erdos332.Curve.smooth_escapes
#print axioms Erdos332.Curve.covers_samples
#print axioms Erdos332.Curve.curved_fit
#print axioms Erdos332.Curve.curved_width
#print axioms Erdos332.Curve.curved_iff
