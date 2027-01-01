import BarPool

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! The compiler realizes every tree rank, with no additive or
multiplicative loss. The equivalence also holds on ill-founded trees. -/
variable {W : Shape}

theorem finite_top {S : Node → Prop} {B : Set Node} (hf : B.Finite) (hne : B.Nonempty)
    {o : Ordinal.{0}} (h : ∀ s ∈ B, ∃ hs : Acc (child S) s, hs.rank < o) :
    ∃ p < o, ∀ s ∈ B, ∃ hs : Acc (child S) s, hs.rank ≤ p := by
  classical
  let v (s : Node) := if hs : Acc (child S) s then hs.rank else 0
  have he (s : Node) (hs : Acc (child S) s) : v s = hs.rank := by
    simp only [v,dite_eq_left hs]
  have hb : hf.toFinset.Nonempty := by
    obtain ⟨s,hs⟩ := hne
    exact ⟨s,hf.mem_toFinset.mpr hs⟩
  obtain ⟨s,hs,hm⟩ := hf.toFinset.exists_max_image v hb
  obtain ⟨ha,hu⟩ := h s (hf.mem_toFinset.mp hs)
  refine ⟨v s,(he s ha).symm ▸ hu,fun u h' => ?_⟩
  obtain ⟨hw,_⟩ := h u h'
  exact ⟨hw,le_trans (he u hw).ge (hm u (hf.mem_toFinset.mpr h'))⟩

theorem floor_upper (hw : tree W) {o : Ordinal.{0}} (hr : below (shapeTree W) o) :
    below (pending (table (testTree W))) o := by
  let S := shapeTree W
  let D := pending (table (testTree W))
  have step (α : Ordinal.{0}) (w : Node)
      (hp : ∀ s ∈ pool W w, ∃ hs : Acc (child S) s, hs.rank ≤ α) :
      ∃ h : Acc (child D) w, h.rank ≤ α := by
    induction α using WellFoundedLT.induction generalizing w with
    | ind α ih =>
      apply ranked
      rintro u ⟨x,rfl,hx⟩
      have hh (s : Node) (hs : s ∈ pool W (x :: w)) : ∃ h : Acc (child S) s, h.rank < α := by
        obtain ⟨v,hv,he⟩ := follows hw hs
        obtain ⟨h,h'⟩ := hp v hv
        exact ⟨h.inv he,lt_of_lt_of_le (h.rank_lt_of_rel he) h'⟩
      obtain ⟨β,hβ,hu⟩ := finite_top (pool_finite hw _) (populated hw hx) hh
      obtain ⟨h,h'⟩ := ih β hβ (x :: w) hu
      exact ⟨h,lt_of_le_of_lt h' hβ⟩
  apply step
  rintro s ⟨hs,_⟩
  cases s with
  | nil => exact hr
  | cons _ _ => simp at hs

theorem exact_rank (hw : tree W) (o : Ordinal.{0}) :
    below (pending (table (testTree W))) o ↔ below (shapeTree W) o :=
  ⟨floor_lower hw,floor_upper hw⟩

theorem tree_complete (hw : tree W) :
    secure (testTree W) ↔ Acc (child (shapeTree W)) [] := by
  rw [rank_iff]
  exact ⟨fun ⟨o,h⟩ => ((exact_rank hw o).mp h).choose,
    fun h => ⟨h.rank,(exact_rank hw _).mpr ⟨h,le_rfl⟩⟩⟩

theorem optimal_tree (hw : tree W) (hc : Primrec W) (o : Ordinal.{0}) :
    (∃ T : Plan, Primrec₂ T ∧ below (pending T) o ∧
      ∀ a, holds (testTree W) a → passes T a) ↔ below (shapeTree W) o := by
  refine ⟨?_,fun h => ⟨_,ptable (pTree hc),floor_upper hw h,
    fun _ => inherited (computes _)⟩⟩
  rintro ⟨_,_,hr,hs⟩
  exact floor_lower hw (least_rank hs hr)

end Erdos332.Quota.Law.Fixed.Inspection
