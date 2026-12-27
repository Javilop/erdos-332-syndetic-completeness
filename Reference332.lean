/-
Definitions in namespace Reference reproduced from
FormalConjectures/ErdosProblems/332.lean at dcfa7ca3db5d975578c930a07ceb4fe03eaa857f.
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
import Certificate332
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.Coprime.Basic

namespace Erdos332.Rise.Separation.Reference

open Filter

/-- Two finite arithmetic progressions sharing a common step scale `g`. -/
structure Block where
  a : ℤ
  b : ℤ
  p : ℤ
  q : ℤ
  L : ℤ
  R : ℤ

/-- Points of the two finite arithmetic progressions specified by `B` at step scale `g`. -/
def points (g : ℤ) (B : Block) : Set ℤ :=
  {t | (∃ i : ℤ, 0 ≤ i ∧ i ≤ B.L ∧ t = B.a + g * B.p * i) ∨
       (∃ j : ℤ, 0 ≤ j ∧ j ≤ B.R ∧ t = B.b + g * B.q * j)}

/-- `d` occurs as a cross-difference between the two progressions of `B` at step scale `g`. -/
def cross (g : ℤ) (B : Block) (d : ℤ) : Prop :=
  ∃ i j : ℤ, 0 ≤ i ∧ i ≤ B.L ∧ 0 ≤ j ∧ j ≤ B.R ∧
    (B.a + g * B.p * i) - (B.b + g * B.q * j) = d

/-- Integer formulation of the largest circular gap of the first `H`
residues `0,v,...,(H-1)v` modulo `q`. A gap bound `G` means that every
`G` consecutive integers contains one of these residues. -/
def gapCertificate (v q : ℤ) (H : ℕ) (G : ℤ) : Prop :=
  0 < G ∧ ∀ t : ℤ, ∃ j : ℕ, j < H ∧ ∃ z : ℤ,
    t ≤ v * j + q * z ∧ v * j + q * z < t + G

/-- `A` approximates the sequence of two-progression blocks `B` at scale `g` within error `C`. -/
def approximates (A : Set ℕ) (g C : ℤ) (B : ℕ → Block) : Prop :=
  ∀ n, ∀ u ∈ points g (B n), ∃ a ∈ A, |(a : ℤ) - u| ≤ C

/-- The exact integer numerator of the largest circular gap. -/
noncomputable def maxGapNumerator (v q : ℤ) (H : ℕ) : ℕ := by
  classical
  exact if h : ∃ G : ℕ, gapCertificate v q H G then Nat.find h else 0

/-- The normalized circular gap `maxGapNumerator v q H / q`. -/
noncomputable def circularGap (v q : ℤ) (H : ℕ) : ℝ := (maxGapNumerator v q H : ℝ) / q

/-- The residue `(B.a - B.b) % g` separating the two progression bases modulo `g`. -/
def residue (g : ℤ) (B : Block) : ℤ := (B.a - B.b) % g

/-- Length of the overlap between the convex hulls of the two progressions
(with optional shift `r`). -/
noncomputable def hullOverlap (g : ℤ) (B : Block) (r : ℤ := 0) : ℝ :=
  max 0 (min ((B.a : ℝ) + g * B.p * B.L) ((B.b : ℝ) + r + g * B.q * B.R) -
    max (B.a : ℝ) ((B.b : ℝ) + r))

/-- Finite circular-gap hull test for a single block `B` at scale `g` and depth `H`. -/
def finiteHullTest (g : ℤ) (H : ℕ) (B : Block) : Prop :=
  ∃ v : ℤ, B.q ∣ B.p * v - 1 ∧
    circularGap v B.q H ≤ hullOverlap g B (residue g B) / ((g : ℝ) * B.p * B.q)

/-- Regularity and approximation hypotheses for a sequence of two-progression blocks `B`. -/
def regularModels (A : Set ℕ) (g C : ℤ) (B : ℕ → Block) : Prop :=
  0 < g ∧ 0 ≤ C ∧
  (∀ n, 0 < (B n).p) ∧ (∀ n, 0 < (B n).q) ∧
  (∀ n, IsCoprime (B n).p (B n).q) ∧
  (∀ n, 0 ≤ (B n).L) ∧ (∀ n, 0 ≤ (B n).R) ∧
  Tendsto (fun n => (B n).p) atTop atTop ∧
  Tendsto (fun n => (B n).q) atTop atTop ∧
  Tendsto (fun n => min (B n).a (B n).b) atTop atTop ∧
  approximates A g C B

/-- Sufficient progression condition: regular two-progression approximations satisfying
either bounded-contact positive hull overlap or the finite circular-gap hull test. -/
def sufficientCondition (A : Set ℕ) : Prop :=
  ∃ (g C : ℤ) (B : ℕ → Block), regularModels A g C B ∧
    ((∃ (K : ℤ) (δ : ℝ), 0 < δ ∧ ∃ᶠ n in atTop,
        δ ≤ hullOverlap g (B n) / ((g : ℝ) * (B n).p * (B n).q) ∧
          ∃ r : ℤ, |r| ≤ K ∧ cross g (B n) r) ∨
      (∃ H : ℕ, 0 < H ∧ ∃ᶠ n in atTop, finiteHullTest g H (B n)))


end Erdos332.Rise.Separation.Reference
