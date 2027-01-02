import Profiles

/-! Independent expanded targets for the extraction rule, the signed
conclusion, the finite bound and its uniform converses. -/
namespace Erdos332
open Finset Profiles
open scoped Classical
noncomputable section
set_option autoImplicit false

example (A : Set ℕ) :
    erdos_332.answer A → HasBoundedGaps (D_A A) := erdos_332 A

example (A : Set ℕ) :
    erdos_332.answer A ↔ ∃ L m : ℕ, 0 < L ∧ 0 < m ∧ ∀ t : ℕ, ∃ p ≥ t,
      ∃ n, ∃ w : ℕ → ℕ → ℕ, Read A L n p w ∧
        (p-m)*(∑ i ∈ range n, ∑ j ∈ range n, ∑ c ∈ range p,
          if w j c = w i c then 1 else (0:ℕ)) < p*n^2 := Iff.rfl

example (A : Set ℕ) (L p a b : ℕ) :
    Entry A L p a b ↔
      p^5*L ≤ a ∧ a ∈ A ∧ b ∈ A ∧ a < b ∧ b < (p+1)^5*L ∧ b ≤ a+p*L ∧
      ∀ z ∈ A, a < z → b ≤ z := Iff.rfl

example (A : Set ℕ) (L n p : ℕ) (w : ℕ → ℕ → ℕ) :
    Read A L n p w ↔
    (∀ i < n, ∀ c < p, w i c < p) ∧ ∃ x y : ℕ → ℕ → ℕ,
    (∀ i < n, ∀ c < p, Entry A L p (x i c) (y i c) ∧
      x i c + w i c * L < y i c ∧ y i c ≤ x i c + w i c * L + L) ∧
    (∀ i < n, ∀ c < p, ∀ j < n, ∀ b < p, i*p+c < j*p+b → x i c < x j b) ∧
    ∀ a b, Entry A L p a b → ∃ i < n, ∃ c < p, a = x i c ∧ b = y i c := Iff.rfl

example {A : Set ℕ} {L m : ℕ} (h : Pass A L m) :
    ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+(((m+1)*L-1:ℕ):ℤ) := h.wide

example {n p m : ℕ} {w : ℕ → ℕ → ℕ} (a : m ≤ p) (b : 0 < n) (c : 0 < p)
    (d : (∑ i ∈ range n, ∑ j ∈ range n, same p w i j) + n ≤ n*(n+p))
    (e : (p-m)*(p-1) < m*n) :
    (p-m)*Profiles.load n p w < p*n^2 := from_bound a b c d e

example {p n m : ℕ} (q : ∃ h : ℕ, h ≠ 0 ∧ p = 2^h + 1)
    (t : ∃ k : ℕ, m = 2^k) (u : m ≤ p-1) :
    (∃ w : ℕ → ℕ → ℕ, (∀ i < n, ∀ c < p, w i c < p) ∧
      (∀ i < n, ∀ j < n, i ≠ j →
        (∑ c ∈ range p, if w j c = w i c then 1 else (0:ℕ)) = 1) ∧
      ∀ i < n, ∀ c < p, m ≤ w i c) ↔ m*n ≤ (p-m)*(p-1) :=
  exact_threshold q t u

example (N : ℕ → ℕ) :
    DyadicSize N ↔ (∀ p, N p ≤ (p-1)^2) ∧
      (∀ p, 0 < N p → ∃ h : ℕ, h ≠ 0 ∧ p = 2^h + 1) := Iff.rfl

example (N : ℕ → ℕ) : Rate N ↔
    ∃ C : ℕ, ∀ t : ℕ, ∃ p ≥ t, 0 < N p ∧ (p-1)^2 ≤ C*N p := Iff.rfl

example (A : Set ℕ) (L : ℕ) (N : ℕ → ℕ) : Realizes A L N ↔
    ∀ p, 0 < N p → ∃ w : ℕ → ℕ → ℕ, Read A L (N p) p w ∧
    ∀ i < N p, ∀ j < N p, i ≠ j →
      (∑ c ∈ range p, if w j c = w i c then 1 else (0:ℕ)) = 1 := Iff.rfl

example {N : ℕ → ℕ} {L : ℕ} (h : DyadicSize N) (l : 0 < L) :
    (∃ A, Realizes A L N) ∧
    (Rate N ↔ ∀ A, Realizes A L N → HasBoundedGaps (D_A A)) ∧
    (¬ Rate N → ∃ A, Realizes A L N ∧ ∀ d ∈ D_A A, d = (0:ℤ)) :=
  classification h l

example {N : ℕ → ℕ} {L : ℕ} (h : DyadicSize N) (l : 0 < L) :
    ∃ A, Realizes A L N ∧
      ∀ m : ℕ, (∃ k : ℕ, m = 2^k) →
        ((∀ t : ℕ, ∃ p ≥ t, (p-m)*(p-1) < m*N p) ↔
          ∀ B, Realizes B L N → Wide B ((m+1)*L-1)) ∧
        (¬Crosses N m → ∀ w < (m+2)*L-1, ¬ Wide A w) :=
  sharp_rate h l

example (p : ℕ) : Profiles.boundary p =
    (if ∃ h : ℕ, h ≠ 0 ∧ p = 2^h + 1 then (p-2)*(p-1)/2 else 0) := rfl

example (p : ℕ) : above p =
    (if ∃ h : ℕ, h ≠ 0 ∧ p = 2^h + 1 then (p-2)*(p-1)/2 + 1 else 0) := rfl

example {L : ℕ} (l : 0 < L) :
    (∃ A, Realizes A L Profiles.boundary ∧ ∀ w < 4*L-1, ¬ Wide A w) ∧
    (∀ A, Realizes A L above → Wide A (3*L-1)) ∧
    ∃ B, Realizes B L above ∧ ∀ w < 3*L-1, ¬ Wide B w := one_row l

example {N : ℕ → ℕ} (d : DyadicSize N) (a : ∀ t, ∃ p ≥ t, 0 < N p) (s : ¬ Rate N) :
    (∃ A, Realizes A 1 N ∧ D_A A = {0}) ∧
    (∃ B, Realizes B 1 N ∧ D_A B = Set.univ) := extremes d a s

example : D_A Set.univ = Set.univ ∧ ¬ erdos_332.answer Set.univ := all_nat

end
end Erdos332

#print axioms Erdos332.Profiles.column
#print axioms Erdos332.Profiles.interchange
#print axioms Erdos332.Profiles.hits
#print axioms Erdos332.Profiles.sparse_load
#print axioms Erdos332.Profiles.from_bound
#print axioms Erdos332.Profiles.sparse_scatter
#print axioms Erdos332.Profiles.scale_ge
#print axioms Erdos332.Profiles.Diverse.pass
#print axioms Erdos332.Profiles.Pass.positive
#print axioms Erdos332.Profiles.Pass.windows
#print axioms Erdos332.Profiles.Pass.wide
#print axioms Erdos332.Profiles.bounded
#print axioms Erdos332.Profiles.Layout.scale_mono
#print axioms Erdos332.Profiles.Layout.low
#print axioms Erdos332.Profiles.Layout.jump
#print axioms Erdos332.Profiles.Layout.up
#print axioms Erdos332.Profiles.Layout.short
#print axioms Erdos332.Profiles.Layout.before
#print axioms Erdos332.Profiles.Layout.later
#print axioms Erdos332.Profiles.Layout.unique
#print axioms Erdos332.Profiles.Layout.identify
#print axioms Erdos332.Profiles.Layout.isolate
#print axioms Erdos332.Profiles.Layout.member
#print axioms Erdos332.Profiles.Layout.read
#print axioms Erdos332.Profiles.Layout.late_pair
#print axioms Erdos332.Profiles.exact_sparse
#print axioms Erdos332.Profiles.sufficient_rate
#print axioms Erdos332.Profiles.has_ceiling
#print axioms Erdos332.Profiles.ceiling_grows
#print axioms Erdos332.Profiles.no_tail
#print axioms Erdos332.Profiles.Arc.available
#print axioms Erdos332.Profiles.Arc.sq_bijective
#print axioms Erdos332.Profiles.Arc.kernel
#print axioms Erdos332.Profiles.Arc.subgroup
#print axioms Erdos332.Profiles.Arc.line_inj
#print axioms Erdos332.Profiles.Arc.on_line
#print axioms Erdos332.Profiles.Arc.once
#print axioms Erdos332.Profiles.Arc.at_origin
#print axioms Erdos332.Profiles.Arc.line_low
#print axioms Erdos332.Profiles.Arc.at_zero
#print axioms Erdos332.Profiles.Arc.line_exact
#print axioms Erdos332.Profiles.Arc.size
#print axioms Erdos332.Profiles.Arc.num_symbols
#print axioms Erdos332.Profiles.Arc.order
#print axioms Erdos332.Profiles.Arc.list_dirs
#print axioms Erdos332.Profiles.Arc.table
#print axioms Erdos332.Profiles.arc_bound
#print axioms Erdos332.Profiles.construct
#print axioms Erdos332.Profiles.exact_threshold
#print axioms Erdos332.Profiles.DyadicSize.side
#print axioms Erdos332.Profiles.DyadicSize.allowed
#print axioms Erdos332.Profiles.make_layout
#print axioms Erdos332.Profiles.sparse_example
#print axioms Erdos332.Profiles.classification
#print axioms Erdos332.Profiles.move_iff
#print axioms Erdos332.Profiles.witness
#print axioms Erdos332.Profiles.crosses_wide
#print axioms Erdos332.Profiles.obstruction
#print axioms Erdos332.Profiles.sharp_rate
#print axioms Erdos332.Profiles.two_threshold
#print axioms Erdos332.Profiles.above_data
#print axioms Erdos332.Profiles.boundary_data
#print axioms Erdos332.Profiles.one_row
#print axioms Erdos332.erdos_332
#print axioms Erdos332.Profiles.swap_back
#print axioms Erdos332.Profiles.all_lags
#print axioms Erdos332.Profiles.full
#print axioms Erdos332.Profiles.includes_zero
#print axioms Erdos332.Profiles.extremes
#print axioms Erdos332.Profiles.all_nat
