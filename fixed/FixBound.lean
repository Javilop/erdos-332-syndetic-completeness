import FixCalendar

/-! A false negative produces a settling-time bound from positive information.
No choice of a particular witness is necessary. -/
namespace Erdos332.Quota.Law.Fixed
set_option autoImplicit false

def decidesUpTo (t c : ℕ) : Prop := ∀ e < t, stops e ↔ seen e c = true

theorem missed {a : Tape} {m : ℕ} (h : ¬scores row a m) :
    ∃ K, ∀ t ≥ K, ∀ c, wins a m (bank t c) → decidesUpTo t c := by
  unfold scores often at h
  push Not at h
  obtain ⟨K,hK⟩ := h
  refine ⟨K,?_⟩
  intro t ht c hc e he
  refine ⟨?_,fun h => seen_stop.mpr ⟨c,h⟩⟩
  intro h
  obtain ⟨s,hs⟩ := releasing h
  by_cases hv : c ≤ s
  · obtain ⟨hn,hw⟩ := load he hs hv
    exact (hK _ (ht.trans hn) (hw.symm ▸ hc)).elim
  exact seen_mono (by omega : s+1 ≤ c) (ping_iff.mp hs).1

def searchHalt (a : Tape) (m K : ℕ) :=
  ∀ e, (¬stops e) ↔ ∃ c, seen e c = false ∧ wins a m (bank (e+K+1) c)

theorem reduction {a : Tape} {A : Set ℕ} {m : ℕ}
    (ha : reads a A) (hw : target A m) (hf : ¬scores row a m) :
    ∃ K, searchHalt a m K := by
  obtain ⟨K,hK⟩ := missed hf
  refine ⟨K,fun e => ⟨?_,?_⟩⟩
  · intro hn
    obtain ⟨c,hc⟩ := available ha hw (e+K+1)
    exact ⟨c,Bool.eq_false_iff.mpr (fun h => hn (seen_stop.mpr ⟨c,h⟩)),hc⟩
  rintro ⟨c,he,hc⟩ hy
  have := (hK (e+K+1) (by omega) c hc e (by omega)).mp hy
  simp [he] at this

def avoidsHalt (a : Tape) : Prop := ∀ m K, ¬searchHalt a m K

theorem exact_at {a : Tape} {A : Set ℕ} (ha : reads a A)
    (hh : avoidsHalt a) {m : ℕ} (hm : 0 < m) :
    scores row a m ↔ exactWidth A m := by
  refine ⟨fun h => fixed_sound ha hm (widen hm h),?_⟩
  intro hw
  by_contra hf
  obtain ⟨K,hK⟩ := reduction ha (exact_target hw) hf
  exact hh m K hK

theorem fixed_rule (A : Set ℕ) : majorityAt row (tape A) → HasBoundedGaps (D_A A) := by
  rintro ⟨m,hm,h⟩
  exact ⟨m,hm,fixed_sound (tape_reads _) hm (widen hm h)⟩

end Erdos332.Quota.Law.Fixed
