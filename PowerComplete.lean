import PowerContinuity
import PowerLabelsSharp

/-! A single real parameter in a pair of power branches suffices to realize
the full third-level obstruction in Erdős 332. -/
noncomputable section
namespace Erdos332.Power
open Set
variable {k : ℕ}

def parameter (k : ℕ) (x : MatrixBits) := beta k (stream k x)
def branches (k : ℕ) (x : MatrixBits) := family k (parameter k x)

theorem parameter_continuous (hk : 3 ≤ k) : Continuous (parameter k) :=
  continuous_beta hk (stream_continuous k) (stream_admissible k)

theorem spec (hk : 3 ≤ k) (x : MatrixBits) :
    1 ≤ parameter k x ∧ nonIntegral k (parameter k x) ∧
    D_A (branches k x) = hull k (stream k x) :=
  realize hk _ (stream_admissible k x)

theorem threshold (hk : 3 ≤ k) (x : MatrixBits) (L : ℕ) :
    (∀ z : ℤ, ∃ d ∈ D_A (branches k x), z ≤ d ∧ d < z + ↑L) ↔
      ∃ m, frequent x m ∧ 2 * 2^(k*m) ≤ L := by
  rw [(spec hk x).2.2]
  exact stream_window_iff (by omega) x L

theorem always_present (hk : 3 ≤ k) (x : MatrixBits) (n : ℕ) :
    (↑(n^k : ℕ) : ℤ) ∈ D_A (branches k x) := by
  rw [(spec hk x).2.2]
  by_cases hn : n = 0
  · exact Or.inl (by simp [hn,show k ≠ 0 by omega])
  exact Or.inr ⟨n,1,by omega,stream_one k x,by simp⟩

theorem avoids (hk : 3 ≤ k) (x : MatrixBits) {i j : ℕ} (h : i < j) :
    (spread k j : ℤ) - spread k i ∉ D_A (branches k x) := by
  rw [(spec hk x).2.2]
  exact spread_avoids (by omega) h

/-- All the sets belong to the same compact family, regardless of the
choice of third-level predicate. Every output has infinitely many distinct
positive recurring differences, even in the negative case. -/
theorem power_complete (hk : 3 ≤ k) :
    ∃ C : Set ℝ, IsCompact C ∧ IsClosed C ∧
      (∀ u ∈ C, 1 ≤ u ∧ nonIntegral k u ∧
        (∀ n : ℕ, (↑(n^k : ℕ) : ℤ) ∈ D_A (family k u)) ∧
        (∀ i j : ℕ, i < j → (spread k j : ℤ) - spread k i ∉ D_A (family k u))) ∧
      (∀ P : Set Tape, SigmaThree P → ∃ b : Tape → ℝ,
        Continuous b ∧ range b ⊆ C ∧ Continuous (fun x => familyTape k (b x)) ∧
        ∀ x, (HasBoundedGaps (D_A (family k (b x))) ↔ x ∈ P) ∧
          (x ∉ P → D_A (family k (b x)) =
            {z : ℤ | z = 0 ∨ ∃ t : ℕ, 1 ≤ t ∧ z.natAbs = t^k})) := by
  have cp := parameter_continuous hk
  refine ⟨range (parameter k),isCompact_range cp,(isCompact_range cp).isClosed,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨(spec hk x).1,(spec hk x).2.1,always_present hk x,fun _ _ h => avoids hk x h⟩
  intro P hp
  obtain ⟨f,hf,h⟩ := universal hp (fun _ => 0)
  refine ⟨parameter k ∘ f,cp.comp hf,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨f x,rfl⟩
  · exact continuous_familyTape (by omega) (cp.comp hf)
      (fun x => (spec hk (f x)).1) (fun x => (spec hk (f x)).2.1)
  · intro x
    change (HasBoundedGaps (D_A (branches k (f x))) ↔ x ∈ P) ∧
      (x ∉ P → D_A (branches k (f x)) = _)
    rw [(spec hk (f x)).2.2]
    exact ⟨(stream_iff (by omega) (f x)).trans (h x).1,
      fun hx => stream_negative (by omega) ((h x).1.not.mpr hx)⟩

end Erdos332.Power
