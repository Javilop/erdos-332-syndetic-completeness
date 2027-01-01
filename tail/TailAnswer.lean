import TailGreedy
import TailDeadline
import TailSharpness

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! The sufficient condition for the full input class at the pinned
question signature. One fixed depth, all late radii, a choice of one
translated window of prescribed size at each radius. -/

namespace Lift

def erdos_332.answer (A : Set ℕ) : Prop :=
  ∃ k t, ∀ R ≥ t, ∃ u,
    R < greedy (trim A (u+R)) (u+horizon R) R k

theorem proof (A : Set ℕ) : erdos_332.answer A ↔ lifted A := by
  simp only [erdos_332.answer,lifted,scanner]

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) :=
  fun h => lift_sound ((proof A).mp h)

theorem unchanged (A B : Set ℕ) (h : ∃ t, ∀ n ≥ t, n ∈ A ↔ n ∈ B) :
    erdos_332.answer A ↔ erdos_332.answer B := by
  obtain ⟨t,ht⟩ := h
  rw [proof,proof]
  exact ⟨lift_transfer ht,lift_transfer (t := t) (fun n hn => (ht n hn).symm)⟩

end Lift

theorem exact_formula (A : Set ℕ) :
    (∃ k, ∀ R, ∃ N, R < greedy (trim A R) N R k) ↔ HasBoundedGaps (D_A A) := by
  rw [← exact]
  simp only [unlimited,scanner]

theorem anchored_same (A B : Set ℕ) (h : ∃ t, ∀ n ≥ t, n ∈ A ↔ n ∈ B) :
    stable A ↔ stable B := by
  obtain ⟨t,ht⟩ := h
  exact ⟨(transfer ht).1,(transfer (t := t) (A := B) (B := A) (fun n hn => (ht n hn).symm)).1⟩

theorem superior (A : Set ℕ) (h : positive A) : Lift.erdos_332.answer A :=
  (Lift.proof _).mpr (all_positive h)

theorem early_accept (A : Set ℕ) (h : eventual A) : stable A := by
  obtain ⟨t,ht⟩ := h
  exact ⟨2,t,fun r hr => (two _ _).mpr (ht _ hr)⟩

theorem previous_and_new (A : Set ℕ) :
    (eventual A → stable A) ∧ (stable A → Lift.erdos_332.answer A) ∧
    (Lift.erdos_332.answer A → unlimited A) :=
  ⟨early_accept A,fun h => (Lift.proof _).mpr (lift_stable h),
    fun h => (exact A).mpr (Lift.erdos_332 A h)⟩

theorem strict_first : stable (grid 21) ∧ ¬eventual (grid 21) := by
  refine ⟨⟨3,0,fun r _ => grid_three r⟩,?_⟩
  rintro ⟨n,h⟩
  exact grid_two (by omega : 20 ≤ n+20) (h _ (by omega))

theorem strict_middle :
    ∃ B, Lift.erdos_332.answer B ∧ ¬ stable B ∧ D_A B = Set.univ := by
  let a : Tape := fun _ => true
  have hp : positive (punched a) := by
    refine runs_positive ⟨1,by decide,fun n => ?_⟩
    obtain ⟨u,_,hu⟩ := padded a n
    exact ⟨u,fun i hi => by rw [one_mul]; exact hu i hi⟩
  refine ⟨_,superior _ hp,?_,full_differences (padded a)⟩
  intro h
  obtain ⟨t,ht⟩ := forced h
  exact Bool.noConfusion (show true = false from ht t le_rfl)

end Erdos332.Quota.Law.Fixed.Inspection.Tail
