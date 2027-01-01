import BarOptimal

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! Parameter-free numerical condition at the pinned signature.
The outer quantifier ranges over finite tests. Each individual test uses one finite prefix. -/

def twoNumbers (A : Set ℕ) :=
  ∀ R, tolerance A R ≤ allowance (obstruction A R)

theorem closed_twoNumbers : IsClosed {a : Tape | twoNumbers (points a)} := by
  have he : {a : Tape | twoNumbers (points a)} =
      ⋂ R, {a : Tape | tolerance (points a) R ≤ allowance (obstruction (points a) R)} := by
    ext a
    simp [twoNumbers]
  rw [he]
  refine isClosed_iInter (fun R => isOpen_compl_iff.mp ?_)
  apply open_local (P := fun a => ¬tolerance (points a) R ≤
    allowance (obstruction (points a) R)) (horizon R)
  intro a d h
  obtain ⟨hl,hr⟩ := local_numbers (A := points a) (B := points d) (R := R)
    (fun i hi => by simp only [points,Set.mem_ofPred_eq,h i hi])
  rw [hl,hr]
  exact id

theorem certificate {A : Set ℕ} (h : twoNumbers A) {r : ℕ} (hr : 0 < r)
    (hf : ∀ R ≥ allowance r, ¬stripe A (horizon R) r 1) :
    exactWidth A (allowance r) := by
  apply frequent_stripe (lt_of_lt_of_le hr ((span_ge r).trans (allot r)))
  intro k
  let R := k + allowance r
  have hR : allowance r ≤ R := Nat.le_add_left _ _
  exact ⟨R,Nat.le_add_right _ _,_,
    (((scalar A).mpr h) r hr R hR).resolve_left (hf R hR)⟩

theorem sharp_example (r : ℕ) (hr : 0 < r) :
    ∃ A : Set ℕ, twoNumbers A ∧ (∀ N, ¬stripe A N r 1) ∧
      (∀ R ≥ allowance r, obstruction A R = r ∧ tolerance A R = allowance r) ∧
      exactWidth A (allowance r) ∧ (∀ m < allowance r, ¬exactWidth A m) :=
  ⟨extreme r,(scalar _).mp (extreme_pass hr),fun _ => over hr,
    fun _ hR => extreme_numbers hr hR,extreme_width hr⟩

theorem no_cover {J : Type} [Countable J] (K : J → Set Tape) (m : J → ℕ)
    (hc : ∀ j, IsClosed (K j)) (hm : ∀ j, 0 < m j)
    (hw : ∀ j, ∀ a ∈ K j, exactWidth (points a) (m j)) :
    Dense {b | D_A (traceSet b) = Set.univ ∧ twoNumbers (traceSet b) ∧
      ∀ j, tape (traceSet b) ∉ K j} := by
  refine (no_closed_bounds K m hc hm hw).mono ?_
  intro b hb
  exact ⟨hb.1,(scalar _).mp hb.2.1,hb.2.2⟩

namespace Direct

def erdos_332.answer (A : Set ℕ) : Prop :=
  ∀ R, tolerance A R ≤ allowance (obstruction A R)

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) :=
  fun h => elementary A ((scalar _).mpr h)

end Direct

end Erdos332.Quota.Law.Fixed.Inspection
