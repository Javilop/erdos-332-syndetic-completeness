import BarExclude

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! Every legal history forces a pending tuple of equal length.
Extending the history needs only one further challenge. -/
variable {W : Shape} {b : Tape} {s : Node} {x : ℕ}

def visited (b : Tape) (s : Node) := ∃ n, snapshot b n = s

theorem visit_step {n : ℕ} (h : snapshot b n = x :: s) :
    snapshot b x = s ∧ snapshot b (x+1) = x :: s := by
  induction n with
  | zero => simp [snapshot] at h
  | succ n ih =>
    rw [snapshot_step] at h
    split at h
    next hx =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      rw [snapshot_step,ite_eq_left hx]
      exact ⟨rfl,rfl⟩
    exact ih h

theorem decode (hw : tree W) (hs : W s = true) {n : ℕ} (hu : ∀ i ∈ s, i < n) :
    snapshot (contains s) n = s := by
  induction n generalizing s with
  | zero =>
    cases s with
    | nil => rfl
    | cons x s => exact False.elim (Nat.not_lt_zero _ (hu x List.mem_cons_self))
  | succ n ih =>
    rw [snapshot_step]
    by_cases h : contains s n = true
    · have hmem : n ∈ s := (contains_mem ..).mp h
      rw [ite_eq_left h]
      cases s with
      | nil => simp at hmem
      | cons i l =>
        obtain ⟨hl,hh⟩ := hw.2 _ _ hs
        have hle := hu i List.mem_cons_self
        have he : n = i := (List.mem_cons.mp hmem).resolve_right (fun h => by
          have := hh n h
          omega)
        subst i
        have ha : snapshot (contains (n :: l)) n = snapshot (contains l) n := by
          apply snapshot_same
          intro j hj
          apply Bool.eq_iff_iff.mpr
          simp only [contains_mem,asSet,Set.mem_ofPred_eq,List.mem_cons,
            ne_of_lt hj,false_or]
        rw [ha,ih hl hh]
    rw [ite_eq_right h]
    apply ih hs
    intro i hi
    have hu' := hu i hi
    have hn : i ≠ n := by rintro rfl;exact h ((contains_mem ..).mpr hi)
    omega

theorem attainable (hw : tree W) (hs : W s = true) :
    ∃ b, validHistory W b ∧ visited b s := by
  obtain ⟨N,hN⟩ := s.finite_toSet.bddAbove
  have he (n : ℕ) (hn : N < n) : snapshot (contains s) n = s :=
    decode hw hs (fun _ hi => lt_of_le_of_lt (hN hi) hn)
  refine ⟨contains s,fun n => ?_,N+1,he _ (by omega)⟩
  apply previous hw (show n ≤ n+N+1 by omega)
  rw [he _ (by omega)]
  exact hs

def confront (W : Shape) (s w : Node) :=
  s.length = w.length ∧ ∀ b, validHistory W b → visited b s → fails (paths W b) w

theorem floor_lower (hw : tree W) {o : Ordinal.{0}}
    (hr : below (pending (table (testTree W))) o) : below (shapeTree W) o := by
  refine comparison (Q := confront W) ?_ ?_ hr
  · rintro s w ⟨he,h⟩ _ ⟨x,rfl,hx⟩
    let u := challenge (x+1) w.length :: w
    have hu : confront W (x :: s) u := by
      refine ⟨by simp [u,he],?_⟩
      rintro b hv ⟨n,hn⟩
      obtain ⟨hp,hq⟩ := visit_step hn
      have hh : w.length < height b (x+1) := by
        rw [← snapshot_size,hq,List.length_cons,he]
        omega
      exact fails_step.mpr ⟨excluded hv hh,h b hv ⟨x,hp⟩⟩
    obtain ⟨b,hv,hs⟩ := attainable hw hx
    exact ⟨u,⟨_,rfl,(floor_iff ..).mpr ⟨b,hu.2 b hv hs⟩⟩,hu⟩
  exact ⟨rfl,fun _ _ _ _ h => by simp [entries] at h⟩

end Erdos332.Quota.Law.Fixed.Inspection
