import TailExact

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! The finite calculation needs only the first missing length at
each stage. No search over trees of possible missing lengths. -/
open scoped Classical

variable {A : Set ℕ} {R N k r : ℕ}

def missing (A : Set ℕ) (N R r t : ℕ) :=
  priceAt r ≤ t ∧ (R < t ∨ ¬stripe A N t (priceAt r))

theorem miss (A : Set ℕ) (N R r : ℕ) : ∃ t, missing A N R r t :=
  ⟨R+1+priceAt r,by omega,Or.inl (by omega)⟩

noncomputable def rise (A : Set ℕ) (N R r : ℕ) := Nat.find (miss A N R r)

noncomputable def greedy (A : Set ℕ) (N R : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => rise A N R (greedy A N R n)

theorem greedy_step (A : Set ℕ) (N R i : ℕ) :
    missing A N R (greedy A N R i) (greedy A N R (i+1)) := by
  rw [greedy]
  exact Nat.find_spec (miss ..)

theorem greedy_strict (A : Set ℕ) (N R : ℕ) : StrictMono (greedy A N R) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  have := jump (greedy A N R i)
  have := (greedy_step A N R i).1
  omega

theorem earliest_path {s : ℕ → ℕ} (hs : valid k R s)
    (h : ∀ i < k, ¬stripe A N (s (i+1)) (priceAt (s i))) :
    greedy A N R k ≤ s k := by
  induction k with
  | zero => rw [greedy];omega
  | succ k ih =>
    have hu := cost_mono (ih ⟨hs.1,fun i hi => hs.2 i (by omega)⟩ (fun i hi => h i (by omega)))
    rw [greedy]
    exact Nat.find_min' (miss A N R _) ⟨hu.trans (hs.2 k (by omega)).1,
      Or.inr (fun hf => h k (by omega) (bigger hu hf))⟩

theorem scanner (A : Set ℕ) (N k R : ℕ) : test A N k R ↔ R < greedy A N R k := by
  constructor
  · intro ht
    by_contra! h
    have hu (i : ℕ) (hi : i < k) : greedy A N R (i+1) ≤ R :=
      ((greedy_strict A N R).monotone (show i+1 ≤ k from hi)).trans h
    obtain ⟨i,hi,hx⟩ := ht (greedy A N R)
      ⟨by rw [greedy],fun i hi => ⟨(greedy_step ..).1,hu i hi⟩⟩
    exact ((greedy_step ..).2.resolve_left (not_lt.mpr (hu i hi))) hx
  intro h s hs
  by_contra! hx
  have he := earliest_path hs hx
  have hh : s k ≤ R := by
    cases k with
    | zero => rw [hs.1];omega
    | succ i => exact (hs.2 i (by omega)).2
  omega

theorem fast {A : Set ℕ} (R N : ℕ) (h : R < k) : test A N k R :=
  fun _ hs => (unconditional hs (h.trans_le (stairs_strict.id_le _))).elim

theorem all_radii (A : Set ℕ) : stable A ↔ ∃ k, ∀ R, inspect A k R := by
  constructor
  · rintro ⟨l,t,h⟩
    refine ⟨l+t,fun r => ?_⟩
    by_cases hr : t ≤ r
    · exact deeper (h r hr) (by omega)
    exact fast _ _ (by omega)
  rintro ⟨l,hl⟩
  exact ⟨l,0,fun r _ => hl r⟩

theorem all_translates (A : Set ℕ) :
    lifted A ↔ ∃ k, ∀ R, ∃ u, test (trim A (u+R)) (u+horizon R) k R := by
  constructor
  · rintro ⟨l,t,h⟩
    refine ⟨l+t,fun r => ?_⟩
    by_cases hr : t ≤ r
    · obtain ⟨u,hu⟩ := h r hr
      exact ⟨u,deeper hu (by omega)⟩
    exact ⟨0,fast _ _ (by omega)⟩
  rintro ⟨l,hl⟩
  exact ⟨l,0,fun r _ => hl r⟩

end Erdos332.Quota.Law.Fixed.Inspection.Tail
