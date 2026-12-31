import HallGoals

/-! Exact obstructions to bounded gaps for common recurring differences, even for infinite families. -/
namespace Erdos332.Quota.Hall
open Finset Erase
open scoped Classical
set_option autoImplicit false

variable {ι : Type*}

def gap (V : ι → Set ℕ) : Prop := ¬thick {d | 0 < d ∧ ∃ i, d ∉ V i}

def jointly (X : ι → Set ℕ) := HasBoundedGaps {d : ℤ | ∀ i, d ∈ D_A (X i)}

def width (X : ι → Set ℕ) (m : ℕ) : Prop :=
  ∀ z : ℤ, ∃ d : ℤ, (∀ i, d ∈ D_A (X i)) ∧ z ≤ d ∧ d < z+(m : ℤ)

theorem signed {X : ι → Set ℕ} {m : ℕ} (hm : 0 < m) :
    width X m ↔ ∀ z : ℕ, 0 < z →
      ∃ d : ℕ, (∀ i, (d : ℤ) ∈ D_A (X i)) ∧ z ≤ d ∧ d < z+m := by
  constructor
  · intro h z hz
    obtain ⟨d,hd,hl,hr⟩ := h (z : ℤ)
    exact ⟨d.toNat,by rwa [show (d.toNat : ℤ) = d by omega],by omega,by omega⟩
  intro h z
  by_cases p : 0 < z
  · obtain ⟨d,hd,hl,hr⟩ := h z.toNat (by omega)
    exact ⟨d,hd,by omega,by omega⟩
  by_cases q : z + (m : ℤ) ≤ 0
  · obtain ⟨d,hd,hl,hr⟩ := h (1-z-m).toNat (by omega)
    exact ⟨-d,fun i => symmetry _ (hd i),by omega,by omega⟩
  obtain ⟨_,hd,_,_⟩ := h 1 (by decide)
  exact ⟨0,fun i => width_zero (hd i),by omega,by omega⟩

theorem gaps (X : ι → Set ℕ) : gap (fun i => recurrent (X i)) ↔ jointly X := by
  constructor
  · intro h
    by_contra hn
    apply h
    intro m hm
    have hu : ¬width X m := fun hh => hn ⟨m,hm,hh⟩
    rw [signed hm] at hu
    push Not at hu
    obtain ⟨z,hz,he⟩ := hu
    refine ⟨z,hz,fun d hl hh => ⟨by omega,?_⟩⟩
    by_contra hb
    push Not at hb
    exact (not_le_of_gt hh) (he d (fun i => (hb i).2) hl)
  rintro ⟨m,hm,hw⟩ ht
  obtain ⟨z,hz,h⟩ := ht m hm
  obtain ⟨d,hd,hl,hr⟩ := (signed (X := X) hm).mp hw z hz
  obtain ⟨i,hi⟩ := (h d hl hr).2
  exact hi ⟨by omega,hd i⟩

theorem mono_gap : Monotone (gap (ι := ι)) := by
  intro V W h hv ht
  apply hv
  intro m hm
  obtain ⟨z,hz,hs⟩ := ht m hm
  refine ⟨z,hz,fun d hl hh => ?_⟩
  obtain ⟨hp,i,hi⟩ := hs d hl hh
  exact ⟨hp,i,fun hx => hi (h i hx)⟩

def unobstructed (A : ι → Set ℕ) (p q : ι → ℕ) :=
  ¬∃ U : ι → Set ℕ, thick {d | ∃ i, d ∈ U i} ∧
    ∀ i, positive (U i) ∧ ¬atMost (A i) (U i) (p i) (q i)

variable {A : ι → Set ℕ} {p q : ι → ℕ}

theorem obstruction_iff : criterion A p q gap ↔ unobstructed A p q := by
  have he (U : ι → Set ℕ) (h : ∀ i, positive (U i)) :
      {d | 0 < d ∧ ∃ i, d ∉ survives (U i)} = {d | ∃ i, d ∈ U i} := by
    ext d
    constructor
    · rintro ⟨hd,i,hi⟩
      exact ⟨i,Classical.byContradiction (fun hn => hi ⟨hd,hn⟩)⟩
    rintro ⟨i,hi⟩
    exact ⟨h i _ hi,i,fun hx => hx.2 hi⟩
  constructor
  · rintro h ⟨U,ht,hu⟩
    apply h U hu
    rw [he U (fun i => (hu i).1)]
    exact ht
  intro h U hu ht
  apply h
  rw [he U (fun i => (hu i).1)] at ht
  exact ⟨U,ht,hu⟩

theorem joint_iff (ha : ∀ i, cofinal (A i)) (hq : ∀ i, 0 < q i) :
    (∃ E : ι → ℕ → ℕ, (∀ i, valid (E i) (A i)) ∧
      ∀ X : ι → Set ℕ, (∀ i, above (E i) (p i) (q i) (X i)) → jointly X) ↔
    unobstructed A p q := by
  rw [← obstruction_iff,← classification ha hq mono_gap]
  simp only [possible,gaps]

theorem same_lists (ha : ∀ i, cofinal (A i)) (g : ι → ℕ → ℕ) (hq : ∀ i, 0 < q i) :
    unobstructed A p q ↔ ∀ X : ι → Set ℕ,
      (∀ i, shifted (sample (g i) (A i)) (p i) (q i) (X i)) → jointly X := by
  rw [← obstruction_iff,← classification ha hq mono_gap,universal ha g hq mono_gap]
  simp only [gaps]

end Erdos332.Quota.Hall
