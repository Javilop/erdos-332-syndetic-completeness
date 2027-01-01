import BarSample

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! The plan may mix all candidate widths in one finite inspection.
Totality is a separate property of the schedule alone. -/

variable {a d : Tape} {T : Plan}

theorem success_mono {l L : Batch} {b B : ℕ} (hl : l ⊆ L) (hb : b ≤ B)
    (h : success a l b) : success a L B := by
  obtain ⟨q,hq,c,hc,hw⟩ := h
  exact ⟨q,hl hq,c,le_trans hc hb,later hb hw⟩

theorem passes_more (h : points a ⊆ points d) (hp : passes T a) : passes T d := by
  intro l b hb
  obtain ⟨q,hq,c,hc,hw⟩ := hp l b hb
  refine ⟨q,hq,c,hc,covers_more (fun i hi => (observed ..).mpr ?_) hw⟩
  have hh := (observed ..).mp hi
  exact ⟨hh.1,h hh.2⟩

theorem all_depths (a : Tape) (i : ℕ) :
    exactWidth (points a) (i+1) ↔ ∀ r, ∃ c, covers a (i,r) c := by
  refine ⟨fun h r => available (reads_points a) (exact_target h) (r+1),?_⟩
  intro hr
  by_contra hn
  obtain ⟨C,hC⟩ := ceiling (reads_points a) (Nat.succ_pos i) hn
  obtain ⟨c,hc⟩ := hr C
  obtain ⟨s,hs,hi⟩ := hC (C+1) (by omega) c
  have hl := (bank_shape (C+1) c).2.2 s hs
  exact hi 0 (level_strict (Nat.succ_pos i) (by omega) (hc s hs))

theorem enough (ht : stops T) (hp : passes T a) : HasBoundedGaps (D_A (points a)) := by
  by_contra hn
  have hf (i : ℕ) : ∃ t, ∀ c, ¬ covers a (i,t) c := by
    have ne : ¬exactWidth (points a) (i+1) := fun h => hn ⟨_,Nat.succ_pos _,h⟩
    simpa only [all_depths,not_forall,not_exists] using ne
  choose f H using hf
  obtain ⟨l,b,hf',hb⟩ := ht f
  obtain ⟨⟨i,t⟩,hp,c,_,hw⟩ := hp l b hb
  have he : t = f i := hf' _ hp
  subst t
  exact H i c (now hw)

def erdos_332.answer (A : Set ℕ) : Prop :=
  ∃ T : Plan, Primrec₂ T ∧ stops T ∧ passes T (tape A)

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := by
  rintro ⟨_,_,ht,hp⟩
  simpa only [points_tape] using enough ht hp

theorem closed_passes (T : Plan) : IsClosed {a | passes T a} := by
  have he : {a | passes T a} = ⋂ l, ⋂ b, {a | T l b = true → success a l b} := by
    ext a
    simp [passes]
  rw [he]
  refine isClosed_iInter (fun l => isClosed_iInter fun b => isOpen_compl_iff.mp ?_)
  apply open_local (P := fun a => ¬(T l b = true → success a l b)) b
  intro a d h
  simp only [success,snapshot_same h]
  exact id

end Erdos332.Quota.Law.Fixed.Inspection
