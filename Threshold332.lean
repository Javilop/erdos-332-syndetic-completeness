import Thin332

/-!
# Sharp threshold for nondecreasing controls on upward jumps

No membership in D(A) is used in the hypothesis, which inspects only
successive gaps and their returns. The threshold persists among sets
of upper Banach density zero.
-/

namespace Erdos332.Rise

open Set
open scoped Classical

/-- Sufficient condition on A for the main question. -/
def riseCondition (A : Set ℕ) : Prop :=
  ∃ (a : ℕ → ℕ) (C : ℕ), StrictMono a ∧ A = range a ∧ returns a ∧
    ∀ i, gap a (i+1) ≤ gap a i + C

theorem erdos_332_rise (A : Set ℕ) (h : riseCondition A) :
    HasBoundedGaps (D_A A) := by
  obtain ⟨a, C, ha, rfl, hr, hc⟩ := h
  exact sufficient ha hr hc

theorem unbounded_counterexample {f : ℕ → ℕ} (hf : Monotone f) (hu : Unbounded f) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ control f a ∧ returns a ∧
      BanachZero (range a) ∧ ¬ HasBoundedGaps (D_A (range a)) := by
  obtain ⟨j,hj⟩ := hu 1
  let c := j+1
  have hc : 0 < c := Nat.succ_pos _
  have hf' : 0 < f c := hj.trans (hf (Nat.le_succ j))
  let u := ramp f c
  have hm : StrictMono u := ramp_mono _ _
  have hp : ∀ i, 0 < u i := fun i => hc.trans_le (hm.monotone (Nat.zero_le i))
  exact ⟨copies u, copies_mono hp, copies_control hm (ramp_law hf hf'), copies_returns _,
    copies_sparse hm hp, holes_persist hm hp (ramp_holes hf hu hc)⟩

/-- A bounded f works on all increasing sequences. Unbounded monotone
controls already fail in the subclass of upper Banach density zero. -/
theorem threshold {f : ℕ → ℕ} (hf : Monotone f) :
    (∃ C : ℕ, ∀ i, f i ≤ C) ↔
      ∀ a : ℕ → ℕ, StrictMono a → control f a → BanachZero (range a) →
        (HasBoundedGaps (D_A (range a)) ↔ returns a) := by
  constructor
  · rintro ⟨C,hC⟩ a ha hl _
    exact iff_returns ha (C := C) fun i => (hl i).trans (Nat.add_le_add_left (hC _) _)
  · intro h
    by_contra hb
    have hu : Unbounded f := by
      intro M
      by_contra hno
      exact hb ⟨M, fun i => le_of_not_ge fun hi => hno ⟨i,hi⟩⟩
    obtain ⟨a,ha,hl,hr,hd,hn⟩ := unbounded_counterexample hf hu
    exact hn ((h a ha hl hd).mpr hr)

/-- The positive case is nonempty even under both sparseness and
unbounded gaps. Every integer is a recurrent difference here. -/
theorem positive_example :
    ∃ a : ℕ → ℕ, StrictMono a ∧ control (fun _ => 1) a ∧ returns a ∧
      BanachZero (range a) ∧ Unbounded (gap a) ∧ D_A (range a) = univ := by
  let u := fun i : ℕ => i+1
  let a := copies u
  have hu : StrictMono u := fun _ _ h => Nat.succ_lt_succ h
  have hp : ∀ i, 0 < u i := fun _ => Nat.succ_pos _
  have ha : StrictMono a := copies_mono hp
  have hall (m N : ℕ) : ∃ i ≥ N, gap a i = m+1 := by
    refine ⟨tri (m+N) + m, ?_, ?_⟩
    · have h : m+N ≤ tri (m+N) := tri_mono.id_le (m+N)
      omega
    · rw [show a = copies u from rfl, copies_gap, resets_block (Nat.le_add_right m N)]
  refine ⟨a, ha, copies_control hu (fun _ => le_rfl), copies_returns u,
    copies_sparse hu hp, fun m => ?_, ?_⟩
  · obtain ⟨i,_,h⟩ := hall m 0
    exact ⟨i,by omega⟩
  · apply Set.eq_univ_of_forall
    intro d
    apply (mem_iff _ _).mpr
    intro N
    by_cases hz : d = 0
    · exact ⟨a N,a N,mem_range_self _,mem_range_self _,ha.id_le _,ha.id_le _,by omega⟩
    obtain ⟨i,hi,hg⟩ := hall (d.natAbs-1) N
    unfold gap at hg
    have h1 := hi.trans (ha.id_le i)
    have h2 := h1.trans (ha.monotone (Nat.le_succ i))
    by_cases hs : 0 < d
    · exact ⟨a (i+1),a i,mem_range_self _,mem_range_self _,h2,h1,by omega⟩
    · exact ⟨a i,a (i+1),mem_range_self _,mem_range_self _,h1,h2,by omega⟩

end Erdos332.Rise
