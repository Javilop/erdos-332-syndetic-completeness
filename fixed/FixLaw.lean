import FixEvents
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-! No independence, stationarity or effective rate of recurrence is
assumed. We need lower semicomputability only on positive finite events. -/
namespace Erdos332.Quota.Law.Fixed
open Nat.Partrec (Code)
open Nat.Partrec.Code MeasureTheory
set_option autoImplicit false

abbrev Bet := ℕ × ℕ × Query
variable {Ω : Type} [MeasurableSpace Ω]

def event (X : Ω → Set ℕ) (Q : Query) := {w | holds Q (X w)}
def exceeds (μ : Measure Ω) (X : Ω → Set ℕ) (v : Bet) :=
  (v.2.1 : ℝ) < (tickets v.1 : ℝ) * μ.real (event X v.2.2)
def positiveLaw (μ : Measure Ω) (X : Ω → Set ℕ) :=
  (∀ n, MeasurableSet {w | n ∈ X w}) ∧ REPred (exceeds μ X)

def stake (m : ℕ) (v : ℕ × ℕ) : Bet := (left v.1,right v.1,menu m (left v.1) v.2)
theorem pstake (m : ℕ) : Primrec (stake m) := by
  open Primrec in
    exact pair (pleft.comp fst) (pair (pright.comp fst) ((pmenu m).comp (pleft.comp fst) snd))

variable {μ : Measure Ω} {X : Ω → Set ℕ}

theorem measurable_event (h : ∀ n, MeasurableSet {w | n ∈ X w}) (Q : Query) :
    MeasurableSet (event X Q) := by
  have he : event X Q = ⋃ l ∈ Q, ⋂ i ∈ l, {w | i ∈ X w} := by
    ext w
    simp [event,holds,Set.subset_def,asSet]
  rw [he]
  exact MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => h i

theorem insurer (hl : positiveLaw μ X) (m : ℕ) :
    ∃ K : ℕ, ∀ t ≥ K, ∀ j ≤ tickets t, (∃ z, exceeds μ X (t,j,menu m t z)) →
      ∃ y, exceeds μ X (t,j,menu m t y) ∧ ∀ c ≤ y, issued t c := by
  have hr := re_compose (P := exceeds μ X) (f := stake m) hl.2 (pstake m).to_comp
  obtain ⟨q,hq⟩ := find_when hr
  refine ⟨Encodable.encode q,?_⟩
  intro t ht j hj h
  have hh := hq (Nat.pair t j)
  simp only [stake,(digits ..).1,(digits ..).2] at hh
  obtain ⟨y,hy,he⟩ := hh h
  exact ⟨y,he,fun _ hc => grant ht hj hy hc⟩

end Erdos332.Quota.Law.Fixed
