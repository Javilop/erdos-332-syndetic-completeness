import BarBaire

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! One fixed program defeats every countable collection of closed
quantitative sufficient conditions, even with no computability restrictions. -/

variable {J : Type} [Countable J]

theorem separation (K : J → Set Tape) (m : J → ℕ)
    (hc : ∀ j, IsClosed (K j)) (hm : ∀ j, 0 < m j)
    (hw : ∀ j, ∀ a ∈ K j, exactWidth (points a) (m j)) :
    Dense {b | D_A (traceSet b) = Set.univ ∧ passes switchPlan (tape (traceSet b)) ∧
      ∀ j, tape (traceSet b) ∉ K j} := by
  let U : J ⊕ ℕ → Set Tape :=
    Sum.elim (fun j => avoidsAt (K j) 0) (fun i => avoidsAt ∅ i)
  have ho : ∀ j, IsOpen (U j) := by
    rintro (j|i)
    · exact avoids_open (hc j) _
    exact avoids_open isClosed_empty _
  have hd : ∀ j, Dense (U j) := by
    rintro (j|i)
    · exact avoids_dense (hm j) (hw j) _
    exact avoids_dense (K := ∅) (by decide : 0 < 1) (fun _ h => False.elim h) _
  refine (dense_iInter_of_isOpen ho hd).mono ?_
  intro b hb
  have ha := Set.mem_iInter.mp hb
  exact ⟨full_trace (b := b) (fun i => (ha (.inr i)).2),accepts_all b,
    fun j => (ha (.inl j)).1⟩

theorem beyond_fixed : Dense {b | D_A (traceSet b) = Set.univ ∧
    erdos_332.answer (traceSet b) ∧ ¬ Fixed.erdos_332.answer (traceSet b)} := by
  have he (j : ℕ × ℕ) (a : Tape) (ha : a ∈ tailClass j) :
      exactWidth (points a) (j.1+1) :=
    lower_bound (reads_points a) (Nat.succ_pos _) ⟨j.2,ha⟩
  refine (separation tailClass (fun j => j.1+1) tail_closed
    (fun _ => Nat.succ_pos _) he).mono ?_
  intro b hb
  obtain ⟨h,_,hs⟩ := hb
  refine ⟨h,switch_answer b,fun hn => ?_⟩
  have hh : tape (traceSet b) ∈ {a | condition a} := hn
  rw [countable_closed.2] at hh
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hh
  exact hs j hj

theorem beyond_clocks :
    ∃ A : Set ℕ, D_A A = Set.univ ∧ erdos_332.answer A ∧
    ∀ i g, Computable g → ¬ explicit (tape A) i g := by
  obtain ⟨b,hb⟩ := beyond_fixed.nonempty
  obtain ⟨h,ha,hn⟩ := hb
  exact ⟨traceSet b,h,ha,fun i g hg hu => hn ⟨i+1,Nat.succ_pos _,explicit_lower hg hu⟩⟩

end Erdos332.Quota.Law.Fixed.Inspection
