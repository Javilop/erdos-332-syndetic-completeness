import BarEquality

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! The finite heights have the exact numerical meaning of a
common bound on the gap width. No supplied rate is used. -/
variable {m : ℕ} {a : Tape}

theorem dead_prefix (h : ¬exactWidth (points a) m) (_hm : 0 < m) :
    ∃ w : Node, w.length = m ∧ fails a w := by
  have hh (i : ℕ) (hi : i < m) : ∃ t, ∀ c, ¬ covers a (i,t) c := by
    have hu : ¬exactWidth (points a) (i+1) := by
      intro hx
      apply h
      intro z
      obtain ⟨d,hd,hl,hr⟩ := hx z
      exact ⟨d,hd,hl,by omega⟩
    simpa only [all_depths,not_forall,not_exists] using hu
  suffices he : ∀ n ≤ m, ∃ w : Node, w.length = n ∧ fails a w from he m le_rfl
  intro n
  induction n with
  | zero => exact fun _ => ⟨[],rfl,by simp [fails,entries]⟩
  | succ n ih =>
    intro hn
    obtain ⟨w,hw,hf⟩ := ih (by omega)
    obtain ⟨t,ht⟩ := hh n hn
    exact ⟨t::w,by simp [hw],fails_step.mpr ⟨by rwa [hw],hf⟩⟩

def finishes (T : Plan) (m : ℕ) := ∀ w : Node, w.length = m → ¬pending T w

theorem finite_height (P : Sensor) (hm : 0 < m) :
    finishes (table P) m ↔ ∀ a, holds P a → exactWidth (points a) m := by
  rw [finishes,least_tree]
  constructor
  · intro h a ha
    by_contra hn
    obtain ⟨w,hw,hf⟩ := dead_prefix hn hm
    exact h w hw ⟨a,ha,hf⟩
  rintro h w hw ⟨a,ha,hf⟩
  exact free_width _ _ hf hm hw.ge (h a ha)

theorem minimum (P : Sensor) (hp : Primrec₂ P) (hm : 0 < m) :
    (∃ T : Plan, Primrec₂ T ∧ finishes T m ∧ ∀ a, holds P a → passes T a) ↔
      ∀ a, holds P a → exactWidth (points a) m := by
  refine ⟨?_,fun h => ⟨_,ptable hp,(finite_height P hm).mpr h,
    fun _ => inherited (computes P)⟩⟩
  rintro ⟨T,_,ht,h⟩
  apply (finite_height P hm).mp
  rw [finishes,least_tree]
  exact fun w hw he => ht w hw (unavoidable h he)

end Erdos332.Quota.Law.Fixed.Inspection
