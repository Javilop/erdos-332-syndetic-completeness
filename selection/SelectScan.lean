import QuotaSlots

/-! Earliest matches in finite bit sequences. Only the specification of the
limit uses a classical choice between success and failure. -/
namespace Erdos332.Quota.Select
set_option autoImplicit false

def scan (p : ℕ → Bool) : ℕ → Option ℕ
  | 0 => none
  | n+1 =>
    match scan p n with
    | some i => some i
    | none => if p n then some n else none

def least (P : ℕ → Prop) (i : ℕ) : Prop := P i ∧ ∀ j < i, ¬ P j

theorem scan_spec (p : ℕ → Bool) (n : ℕ) :
    (scan p n = none → ∀ i < n, p i ≠ true) ∧
    ∀ i, scan p n = some i → i < n ∧ least (fun j => p j = true) i := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan]
    cases h : scan p n with
    | some i =>
      have h' := ih.2 i h
      simp only [reduceCtorEq, false_implies, Option.some.injEq, true_and]
      intro j hj
      exact hj ▸ ⟨by omega, h'.2⟩
    | none =>
      have h' := ih.1 h
      by_cases hp : p n = true
      · simp only [hp, ite_true, reduceCtorEq, false_implies, Option.some.injEq, true_and]
        intro j hj
        exact hj ▸ ⟨by omega, hp, h'⟩
      simp only [ite_eq_right hp, forall_const, reduceCtorEq, false_implies, and_true]
      intro i hi
      by_cases e : i = n
      · exact e.symm ▸ hp
      exact h' i (by omega)

theorem scan_local {p q : ℕ → Bool} (n : ℕ) (h : ∀ i < n, p i = q i) :
    scan p n = scan q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan, scan, ih (fun i hi => h i (by omega)), h n (by omega)]

open scoped Classical

noncomputable def first (P : ℕ → Prop) : Option ℕ :=
  if h : ∃ i, P i then some (Nat.find h) else none

theorem first_none {P : ℕ → Prop} (h : first P = none) (n : ℕ) : ¬ P n := by
  intro hn
  simp [first, show ∃ i, P i from ⟨n,hn⟩] at h

theorem first_some {P : ℕ → Prop} {i : ℕ} (h : first P = some i) :
    least P i := by
  unfold first at h
  split at h
  next hh =>
    cases Option.some.inj h
    exact ⟨Nat.find_spec hh, fun _ hj => Nat.find_min hh hj⟩
  contradiction

theorem eventually_first (p : ℕ → Bool) (P : ℕ → Prop) (h : ∀ i, p i = true ↔ P i) :
    ∃ k, ∀ n ≥ k, scan p n = first P := by
  cases hh : first P with
  | none =>
    refine ⟨0,fun n _ => ?_⟩
    cases hs : scan p n with
    | none => rfl
    | some i => exact (first_none hh i ((h i).mp ((scan_spec p n).2 i hs).2.1)).elim
  | some i =>
    obtain ⟨hi,hmin⟩ := first_some hh
    refine ⟨i+1,fun n hn => ?_⟩
    cases hs : scan p n with
    | none => exact ((scan_spec p n).1 hs i hn ((h i).mpr hi)).elim
    | some j =>
      obtain ⟨_,hj,hjmin⟩ := (scan_spec p n).2 j hs
      rcases lt_trichotomy j i with lt|eq|gt
      · exact (hmin j lt ((h j).mp hj)).elim
      · rw [eq]
      exact (hjmin i gt ((h i).mpr hi)).elim

end Erdos332.Quota.Select
