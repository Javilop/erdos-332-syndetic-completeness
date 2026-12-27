import ClockThin332
import ClockSparse332

/-! # No deterministic finite state solution with an arbitrary clock

The two inputs agree on recurrence of every member of any prescribed
countable family of instantaneous state/bit tests. All tests may depend
on the absolute input position, as may the state transition function.
The two inputs satisfy the same arbitrarily slow prescribed count bound.
-/

noncomputable section
namespace Erdos332.Clock
open Set
open scoped Classical
set_option autoImplicit false

variable {S : Type} [Finite S] (T : Step S) (P : Tests S) (s : S)

/-- The positive input has cofinite signed recurring differences. The negative
one has only the diagonal. Their recurrence profiles agree exactly. -/
theorem indistinguishable (g : ℕ → ℕ) (hg : Monotone g)
    (hu : ∀ M : ℕ, ∃ n, M ≤ g n) :
    ∃ a b : Tape, a ∈ budget g ∧ b ∈ budget g ∧
      BanachZero (ones a) ∧ BanachZero (ones b) ∧
      (D_A (ones a))ᶜ.Finite ∧ D_A (ones b) = {0} ∧
      ∀ e, recurs T P s a e ↔ recurs T P s b e := by
  let _ : Fintype S := Fintype.ofFinite S
  choose h hh using hu
  obtain ⟨L,hs,hq⟩ := plan_exists T P (fun j => h (2*j+2))
  obtain ⟨U,⟨R,hR⟩,he⟩ := L.select T P s hs
  have hp : ∀ j, 2*j+2 ≤ g (L.x j) := fun j => (hh _).trans (hg (hq j))
  refine ⟨L.word U,L.word ∅,L.budget_bound U hg hp,L.budget_bound ∅ hg hp,
          L.banach U,L.banach ∅,?_,L.delayed,he⟩
  apply (finite_Icc (-(R : ℤ)) R).subset
  intro d hd
  have hl : d.natAbs < R := by
    by_contra! h
    exact hd (L.cofinite U hR d h)
  exact ⟨by omega,by omega⟩

/-- A direct form with no upper bound on the number of input ones. -/
theorem indistinguishable_simple :
    ∃ a b : Tape, (D_A (ones a))ᶜ.Finite ∧ D_A (ones b) = {0} ∧
      ∀ e, recurs T P s a e ↔ recurs T P s b e := by
  obtain ⟨a,b,_,_,_,_,ha,hb,h⟩ :=
    indistinguishable T P s id monotone_id (fun M => ⟨M,le_rfl⟩)
  exact ⟨a,b,ha,hb,h⟩

theorem gaps_cofinite {D : Set ℤ} (h : Dᶜ.Finite) : HasBoundedGaps D := by
  obtain ⟨l,hl⟩ := h.bddBelow
  obtain ⟨u,hu⟩ := h.bddAbove
  refine ⟨u.natAbs+l.natAbs+2,by omega,fun z => ?_⟩
  by_cases hz : z ∈ D
  · exact ⟨z,hz,le_rfl,by omega⟩
  · have hlo := hl (show z ∈ Dᶜ from hz)
    have hhi := hu (show z ∈ Dᶜ from hz)
    have hm : u+1 ∈ D := by
      by_contra hh
      have := hu (show u+1 ∈ Dᶜ from hh)
      omega
    exact ⟨u+1,hm,by omega,by omega⟩

theorem gaps_fails : ¬ HasBoundedGaps {0} := by
  rintro ⟨_,_,h⟩
  obtain ⟨z,hz,hl,_⟩ := h 1
  change z = 0 at hz
  omega

/-- Even arbitrary decoding of the full countable recurrence profile fails.
A decoder seeing the entire time-stamped output sequence is outside this model. -/
theorem no_decoder (decode : (ℕ → Prop) → Prop) :
    ¬∀ w : Tape, decode (recurs T P s w) ↔ HasBoundedGaps (D_A (ones w)) := by
  intro h
  obtain ⟨a,b,ha,hb,he⟩ := indistinguishable_simple T P s
  have eq : recurs T P s a = recurs T P s b := funext fun e => propext (he e)
  have hy := (h a).mpr (gaps_cofinite ha)
  rw [eq] at hy
  have hn := (h b).mp hy
  rw [hb] at hn
  exact gaps_fails hn

/-- The state before reading bit n is read T w 0 n s. A score can use n
and the current bit as well. A finite liminf means a finite threshold is
visited arbitrarily late. -/
def lowAt (o : ℕ → S → Bool → ℕ) (w : Tape) (C : ℕ) : Prop :=
  ∀ N, ∃ n ≥ N, o n (read T w 0 n s) (w n) ≤ C

/-- The same extended-natural liminf, encoded by all its threshold cuts.
Hence even a nonmonotone yes/no rule on that liminf is impossible. -/
theorem same_liminf (o : ℕ → S → Bool → ℕ) :
    ∃ a b : Tape, (D_A (ones a))ᶜ.Finite ∧ D_A (ones b) = {0} ∧
      ∀ C, lowAt T s o a C ↔ lowAt T s o b C :=
  indistinguishable_simple T (fun C n v bit => o n v bit ≤ C) s

theorem no_liminf_decision (o : ℕ → S → Bool → ℕ) :
    ¬∀ w, (∃ C, lowAt T s o w C) ↔ HasBoundedGaps (D_A (ones w)) :=
  no_decoder T (fun C n v bit => o n v bit ≤ C) s (fun f => ∃ C, f C)

/-- Direct negation of the exact lower-cut recovery guarantee for this
machine, with the same integer window convention as HasBoundedGaps. -/
theorem no_liminf_optimum (o : ℕ → S → Bool → ℕ) :
    ¬∀ w C, lowAt T s o w C ↔
      0 < C ∧ ∀ z : ℤ, ∃ d ∈ D_A (ones w), z ≤ d ∧ d < z + C := by
  intro h
  exact no_liminf_decision T s o (fun w => exists_congr (fun C => h w C))

/-- Deterministic Muller conditions, also covering Büchi and parity.
The state histories themselves need not coincide. -/
theorem no_muller (accept : Set S → Prop) :
    ¬∀ w, accept {v | ∀ N, ∃ n ≥ N, read T w 0 n s = v} ↔
      HasBoundedGaps (D_A (ones w)) := by
  intro h
  obtain ⟨m,⟨f⟩⟩ := Finite.exists_equiv_fin S
  let tag (v : S) := (f v).val
  have inj : Function.Injective tag := fun _ _ he => f.injective (Fin.ext he)
  let Q : Tests S := fun e _ v _ => tag v = e
  apply no_decoder T Q s (fun R => accept {v | R (tag v)})
  intro w
  have ident : {v | recurs T Q s w (tag v)} = {v | ∀ N, ∃ n ≥ N, read T w 0 n s = v} := by
    ext v
    simp only [mem_ofPred_eq,recurs,Q,inj.eq_iff]
  change accept {v | recurs T Q s w (tag v)} ↔ _
  rw [ident]
  exact h w

end Erdos332.Clock
