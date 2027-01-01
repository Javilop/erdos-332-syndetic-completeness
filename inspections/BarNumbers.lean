import BarStrong

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! A single comparison of two bounded integer statistics.
Both searches have the same default value R+1. -/
open scoped Classical

def firstMiss (A : Set ℕ) (R j : ℕ) :=
  0 < j ∧ (R < j ∨ ¬stripe A (horizon R) j 1)

def firstPass (A : Set ℕ) (R m : ℕ) :=
  0 < m ∧ (R < m ∨ stripe A (horizon R) R m)

theorem miss_exists (A : Set ℕ) (R : ℕ) : ∃ j, firstMiss A R j :=
  ⟨R+1,Nat.succ_pos _,Or.inl (Nat.lt_succ_self _)⟩

theorem pass_exists (A : Set ℕ) (R : ℕ) : ∃ m, firstPass A R m :=
  ⟨R+1,Nat.succ_pos _,Or.inl (Nat.lt_succ_self _)⟩

noncomputable def obstruction (A : Set ℕ) (R : ℕ) := Nat.find (miss_exists A R)
noncomputable def tolerance (A : Set ℕ) (R : ℕ) := Nat.find (pass_exists A R)

theorem ranges (A : Set ℕ) (R : ℕ) :
    0 < obstruction A R ∧ obstruction A R ≤ R+1 ∧
    0 < tolerance A R ∧ tolerance A R ≤ R+1 :=
  ⟨(Nat.find_spec (miss_exists A R)).1,Nat.find_min' _ ⟨Nat.succ_pos _,Or.inl (Nat.lt_succ_self _)⟩,
   (Nat.find_spec (pass_exists A R)).1,Nat.find_min' _ ⟨Nat.succ_pos _,Or.inl (Nat.lt_succ_self _)⟩⟩

theorem scalar (A : Set ℕ) : simple A ↔
    ∀ R, tolerance A R ≤ allowance (obstruction A R) := by
  constructor
  · intro h R
    let j := obstruction A R
    have hm : firstMiss A R j := Nat.find_spec _
    by_cases hz : allowance j ≤ R
    · have hj : j ≤ R := (span_ge j).trans ((allot j).trans hz)
      have hs := (h j hm.1 R hz).resolve_left (hm.2.resolve_left (not_lt.mpr hj))
      exact Nat.find_min' (pass_exists A R) (show firstPass A R (allowance j) from
        ⟨lt_of_lt_of_le hm.1 ((span_ge j).trans (allot j)),Or.inr hs⟩)
    exact le_trans (ranges A R).2.2.2 (lt_of_not_ge hz)
  intro h r hr R hR
  apply Classical.or_iff_not_imp_left.mpr
  intro hn
  have hj : obstruction A R ≤ r :=
    Nat.find_min' (miss_exists A R) ⟨hr,Or.inr hn⟩
  have hm := (h R).trans (allot_mono hj)
  have he : firstPass A R (tolerance A R) := Nat.find_spec _
  exact bigger hm (he.2.resolve_left (not_lt.mpr (hm.trans hR)))

theorem local_stripe {A B : Set ℕ} {N t m : ℕ}
    (h : ∀ i < N, i ∈ A ↔ i ∈ B) (ha : stripe A N t m) : stripe B N t m := by
  obtain ⟨x,⟨hx,hy⟩,hz⟩ := ha
  refine ⟨x,⟨fun i hi => ?_,hy⟩,fun s hs => ?_⟩
  · obtain ⟨h1,h2,h3⟩ := hx i hi
    exact ⟨h1,h2,(h _ (by omega)).mp h3⟩
  obtain ⟨i,hi,hu,hh⟩ := hz s hs
  exact ⟨i,hi,hu,(h _ (hx i (by omega)).2.1).mp hh⟩

theorem local_numbers {A B : Set ℕ} {R : ℕ}
    (h : ∀ i < horizon R, i ∈ A ↔ i ∈ B) :
    obstruction A R = obstruction B R ∧ tolerance A R = tolerance B R := by
  have he (r m : ℕ) : stripe A (horizon R) r m ↔ stripe B (horizon R) r m :=
    ⟨local_stripe h,local_stripe (fun i hi => (h i hi).symm)⟩
  constructor
  · unfold obstruction
    apply Nat.find_congr'
    intro n
    simp only [firstMiss,he]
  unfold tolerance
  apply Nat.find_congr'
  intro n
  simp only [firstPass,he]

end Erdos332.Quota.Law.Fixed.Inspection
