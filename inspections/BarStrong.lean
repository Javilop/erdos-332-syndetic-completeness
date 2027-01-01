import BarQuiet

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! The two inspections use only a fixed polynomial prefix. The
condition covers the entire switch family from the category argument. -/

variable {b : Tape} {r R : ℕ}

theorem late {H : ℕ} (hR : 0 < R) (hl : height b (spanTime R) < H) :
    stripe (traceSet b) (horizon R) R (H*(H+1)) := by
  let v := address b R
  have lo (i : ℕ) (_ : i < R) : R ≤ v i :=
    (Nat.le_add_right R i).trans (Nat.right_le_pair ..)
  have hi (i : ℕ) (h : i < R) : v i < spanTime R := slot_lt h (index_le b R i)
  have inc (i j : ℕ) (h : i < j) (_ : j < R) : v i < v j :=
    slot_order hR h (index_le ..) (index_le ..)
  refine ⟨_,shell_row le_rfl b lo hi inc,?_⟩
  intro z hz
  obtain ⟨i,hi,hu,he⟩ := quiet_gain hl hz
  exact ⟨i,hi,hu,v i,Or.inr (congrArg (anchor (v i) + ·) he.symm)⟩

theorem on_trace (b : Tape) : simple (traceSet b) := by
  intro r hr R hR
  have he := (span_ge r).trans ((allot r).trans hR)
  by_cases hh : spanTime r ≤ height b (spanTime R)
  · exact Or.inl (early_full hr he hh)
  exact Or.inr (late (lt_of_lt_of_le hr he) (not_le.mp hh))

theorem all_lanes (A : Set ℕ) (h : lanes (tape A)) : simple A := by
  obtain ⟨b,hb⟩ := h
  rw [points_tape] at hb
  exact simple_more hb (on_trace b)

theorem no_closed_bounds {J : Type} [Countable J] (K : J → Set Tape) (m : J → ℕ)
    (hc : ∀ j, IsClosed (K j)) (hm : ∀ j, 0 < m j)
    (hw : ∀ j, ∀ a ∈ K j, exactWidth (points a) (m j)) :
    Dense {b | D_A (traceSet b) = Set.univ ∧ simple (traceSet b) ∧
      ∀ j, tape (traceSet b) ∉ K j} := by
  refine (separation K m hc hm hw).mono ?_
  intro b hb
  exact ⟨hb.1,on_trace b,hb.2.2⟩

theorem simple_escapes :
    ∃ A : Set ℕ, D_A A = Set.univ ∧ simple A ∧ ¬ Fixed.erdos_332.answer A := by
  obtain ⟨b,hb⟩ := beyond_fixed.nonempty
  exact ⟨traceSet b,hb.1,on_trace b,hb.2.2⟩

theorem bigger {A : Set ℕ} {N t m k : ℕ} (hm : m ≤ k) (h : stripe A N t m) :
    stripe A N t k := by
  obtain ⟨x,hx,he⟩ := h
  refine ⟨x,hx,?_⟩
  intro z hz
  obtain ⟨i,hi,hk,hu⟩ := he z (by omega)
  exact ⟨i,hi,by omega,hu⟩

theorem allot_mono : Monotone allowance := by
  intro i j h
  have hs : spanTime i ≤ spanTime j :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h) _
  exact Nat.mul_le_mul hs (Nat.add_le_add_right hs 1)

end Erdos332.Quota.Law.Fixed.Inspection
