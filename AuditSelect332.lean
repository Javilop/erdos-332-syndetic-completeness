import SelectMain332
import SelectFinite332

/-! # Public statements, assumptions and executable controls -/

namespace Erdos332.Select
open Set Staircase Anticipation
set_option autoImplicit false

theorem fixed_threshold (h : ℕ → ℕ) {C : ℕ} (hc : 0 < C) :
    (∃ F : Tape → Tape,
      (∀ a b n, (∀ j ≤ n+h n, a j = b j) → ∀ j ≤ n, F a j = F b j) ∧
      ∀ a, Bound (ones a) C → ∃ x y, Witness a (F a) x y C) ↔
    ∀ K, ∃ N, ∀ n ≥ N, K ≤ h n := by
  change _ ↔ Grows h
  rw [← known_iff h hc]
  constructor
  · rintro ⟨F,read,works⟩
    exact ⟨F,fun a b n e j hj => read a b n (fun i hi =>
      e i (Nat.lt_succ_of_le hi)) j (Nat.le_of_lt_succ hj),works⟩
  · rintro ⟨F,read,works⟩
    exact ⟨F,fun a b n e j hj => read a b n (fun i hi =>
      e i (Nat.le_of_lt_succ hi)) j (Nat.lt_succ_of_le hj),works⟩

theorem unknown_cofinite :
    ¬ ∃ f : Domain → Tape, Continuous f ∧
      ∀ a : Domain, ∃ C x y, Witness a.val (f a) x y C :=
  no_promised_selector (Subset.refl Domain)

theorem unknown_gap :
    ¬ ∃ f : locus → Tape, Continuous f ∧
      ∀ a : locus, ∃ C x y, Witness a.val (f a) x y C :=
  no_promised_selector domain_subset_locus

#print axioms fixed_threshold
#print axioms pointwise_iff
#print axioms sparse_iff
#print axioms flexible_iff
#print axioms selects_iff
#print axioms Scan.readAt_spec
#print axioms Scan.run_correct
#print axioms Scan.run_iff
#print axioms Scan.run_selects_iff
#print axioms continuous_counterexample
#print axioms no_continuous_selector
#print axioms unknown_cofinite
#print axioms unknown_gap

/- These tests check executable behaviour only. The theorems above
are independent of these particular evaluations. -/
private def dips (i : ℕ) := if i % 2 = 0 then i+4 else i/2
private def sample (h : ℕ → ℕ) (C : ℕ) (a : Tape) :=
  (List.range 21).filter (Scan.run h C a)

-- Early budget 4 at 0 is unsafe because the next budget is zero.
#guard sample dips 2 (fun _ => true) == [2,3,4,5,6,8,9,11,12,13,14,16,17,20]
-- Full input, but anticipation one cannot pay for the first tent peak.
#guard sample (fun _ => 1) 1 (fun _ => true) == [0,1,2,3]
-- The same periodic input with two different supplied bounds.
#guard sample id 1 (fun j => decide (j%2 = 0)) == []
#guard sample id 2 (fun j => decide (j%2 = 0)) == [2,4,6,8,10,12,14,16,18,20]

end Erdos332.Select
