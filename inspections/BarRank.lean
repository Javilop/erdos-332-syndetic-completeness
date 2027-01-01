import BarPlay

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! A rank comparison via a forward simulation. The result handles
ill-founded trees as well as equality of exact ordinal ranks. -/

def below (S : Node → Prop) (o : Ordinal.{0}) :=
  ∃ h : Acc (child S) [], h.rank ≤ o

theorem ranked {S : Node → Prop} {s : Node} {o : Ordinal.{0}}
    (h : ∀ u, child S u s → ∃ hu : Acc (child S) u, hu.rank < o) :
    ∃ hs : Acc (child S) s, hs.rank ≤ o := by
  have hs : Acc (child S) s := Acc.intro s fun u hu => (h u hu).choose
  refine ⟨hs,?_⟩
  rw [Acc.rank_eq]
  apply Ordinal.iSup_le
  rintro ⟨u,hu⟩
  obtain ⟨_,hk⟩ := h u hu
  exact Order.succ_le_iff.mpr hk

theorem comparison {S V : Node → Prop} {Q : Node → Node → Prop}
    (sim : ∀ s v, Q s v → ∀ u, child S u s → ∃ w, child V w v ∧ Q u w)
    (start : Q [] []) {o : Ordinal.{0}} (ha : below V o) : below S o := by
  have h (v : Node) (hv : Acc (child V) v) :
      ∀ s, Q s v → ∃ hs : Acc (child S) s, hs.rank ≤ hv.rank := by
    induction hv with
    | intro v hh ih =>
      intro s hq
      apply ranked
      intro u hu
      obtain ⟨w,hw,hqu⟩ := sim s v hq u hu
      obtain ⟨h',hw'⟩ := ih w hw u hqu
      exact ⟨h',lt_of_le_of_lt hw' (Acc.rank_lt_of_rel (Acc.intro v hh) hw)⟩
  obtain ⟨hv,ho⟩ := ha
  obtain ⟨hs,hle⟩ := h _ hv [] start
  exact ⟨hs,hle.trans ho⟩

theorem least_rank {P : Sensor} {T : Plan}
    (h : ∀ a, holds P a → passes T a) {o : Ordinal.{0}}
    (ht : below (pending T) o) : below (pending (table P)) o := by
  rw [least_tree]
  refine comparison (Q := Eq) ?_ rfl ht
  rintro s _ rfl u ⟨x,hx,hu⟩
  exact ⟨u,⟨x,hx,unavoidable h hu⟩,rfl⟩

theorem rank_iff (P : Sensor) :
    secure P ↔ ∃ o : Ordinal.{0}, below (pending (table P)) o := by
  rw [normal (computes P),terminates]
  exact ⟨fun h => ⟨h.rank,h,le_rfl⟩,fun ⟨_,h,_⟩ => h⟩

end Erdos332.Quota.Law.Fixed.Inspection
