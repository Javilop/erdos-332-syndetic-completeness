import BarDirect

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! The two inspections read just [R, (4 R²+2)³).
Only the small full-strip inspection needs the moving left endpoint. -/

open scoped Classical

def trim (A : Set ℕ) (R : ℕ) := {i | R ≤ i ∧ i ∈ A}

def pass (A : Set ℕ) (R : ℕ) :=
  tolerance A R ≤ allowance (obstruction (trim A R) R)

def eventual (A : Set ℕ) := ∃ k, ∀ R ≥ k, pass A R

theorem tol_iff {A : Set ℕ} {R m : ℕ} (hm : 0 < m) (hr : m ≤ R) :
    tolerance A R ≤ m ↔ stripe A (horizon R) R m := by
  constructor
  · intro h
    have hp : firstPass A R (tolerance A R) := Nat.find_spec _
    exact bigger h (hp.2.resolve_left (by omega))
  intro h
  exact Nat.find_min' (pass_exists A R) ⟨hm, Or.inr h⟩

theorem tol_trim (A : Set ℕ) (R : ℕ) :
    tolerance (trim A R) R = tolerance A R := by
  have he (m : ℕ) : stripe (trim A R) (horizon R) R m ↔ stripe A (horizon R) R m := by
    refine ⟨stripe_more (A := trim A R) (fun _ h => h.2), ?_⟩
    rintro ⟨x, ⟨hx, hy⟩, hz⟩
    refine ⟨x, ⟨fun i hi => ?_, hy⟩,fun s hs => ?_⟩
    · obtain ⟨h1,h2,h3⟩ := hx i hi
      exact ⟨h1,h2,h1,h3⟩
    obtain ⟨i,hi,hu,hh⟩ := hz s hs
    have := (hx i (by omega)).1
    exact ⟨i,hi,hu,by omega,hh⟩
  unfold tolerance
  apply Nat.find_congr'
  intro m
  simp only [firstPass,he]

theorem local_pass {A B : Set ℕ} {R : ℕ}
    (h : ∀ i ≥ R, i < horizon R → (i ∈ A ↔ i ∈ B)) :
    pass A R ↔ pass B R := by
  have he : ∀ i < horizon R, i ∈ trim A R ↔ i ∈ trim B R := by
    intro i hi
    exact ⟨fun e => ⟨e.1,(h i e.1 hi).mp e.2⟩,fun e => ⟨e.1,(h i e.1 hi).mpr e.2⟩⟩
  obtain ⟨hj,ht⟩ := local_numbers he
  unfold pass
  rw [← tol_trim A R,hj,ht,tol_trim]

theorem invariant {A B : Set ℕ} (h : ∃ k, ∀ i ≥ k, i ∈ A ↔ i ∈ B) :
    eventual A ↔ eventual B := by
  obtain ⟨k,hk⟩ := h
  have he (R : ℕ) (hr : k ≤ R) : pass A R ↔ pass B R :=
    local_pass (fun i hi _ => hk i (le_trans hr hi))
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t+k,fun R hr => (he R (by omega)).mp (ht R (by omega))⟩
  rintro ⟨t,ht⟩
  exact ⟨t+k,fun R hr => (he R (by omega)).mpr (ht R (by omega))⟩

theorem enough (A : Set ℕ) (h : eventual A) :
    exactWidth A 1 ∨ ∃ r, 0 < r ∧
      (∃ k, ∀ R ≥ k, ¬stripe (trim A R) (horizon R) r 1) ∧ exactWidth A (allowance r) := by
  obtain ⟨k,hk⟩ := h
  by_cases hf : ∀ r : ℕ, 0 < r → ∀ t, ∃ R ≥ t, stripe (trim A R) (horizon R) r 1
  · left
    apply frequent_stripe (by decide)
    intro t
    obtain ⟨R,_,hs⟩ := hf (t+1) (by omega) k
    exact ⟨_,Nat.le_succ _,horizon R,stripe_more (A := trim A R) (fun _ p => p.2) hs⟩
  push Not at hf
  obtain ⟨r,hr,t,ht⟩ := hf
  right
  have hm := lt_of_lt_of_le hr ((span_ge r).trans (allot r))
  refine ⟨r,hr,⟨t,ht⟩,frequent_stripe hm ?_⟩
  intro l
  let R := k+t+l+allowance r
  have hj : obstruction (trim A R) R ≤ r :=
    Nat.find_min' (miss_exists (trim A R) R) ⟨hr,Or.inr (ht R (by unfold R; omega))⟩
  refine ⟨R,by unfold R; omega,horizon R,(tol_iff hm (by unfold R; omega)).mp ?_⟩
  exact (hk R (by unfold R; omega)).trans (allot_mono hj)

def erdos_332.answer (A : Set ℕ) : Prop :=
  ∃ k, ∀ R ≥ k, tolerance A R ≤ allowance (obstruction (trim A R) R)

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := by
  intro h
  rcases enough A h with hw|⟨r,hr,_,hw⟩
  · exact ⟨1,by decide,hw⟩
  exact ⟨_,lt_of_lt_of_le hr ((span_ge r).trans (allot r)),hw⟩

end Erdos332.Quota.Law.Fixed.Inspection.Tail
