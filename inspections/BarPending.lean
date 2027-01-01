import BarEscape
import Mathlib.SetTheory.Ordinal.Rank

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! Demands are stored in reverse order. Width 1 is challenged
first. Pending means that the plan has issued no compatible test. -/

abbrev Node := List ℕ
def entries : Node → Batch
  | [] => []
  | t :: s => (s.length,t) :: entries s

def pending (T : Plan) (s : Node) :=
  ∀ l ⊆ entries s, ∀ b, T l b ≠ true

def fails (a : Tape) (s : Node) :=
  ∀ q ∈ entries s, ∀ c, ¬ covers a q c

def child (S : Node → Prop) (u s : Node) :=
  ∃ x, u = x :: s ∧ S u

def floorTree (P : Sensor) (s : Node) := ∃ a, holds P a ∧ fails a s

variable {T : Plan} {P : Sensor} {a d : Tape} {s : Node} {x : ℕ}

theorem lower_fails (hd : points d ⊆ points a) (hf : fails a s) : fails d s :=
  fun q hq c hu => hf q hq c (covers_more hd hu)

theorem fails_step : fails a (x :: s) ↔
    (∀ c, ¬covers a (s.length,x) c) ∧ fails a s := by
  simp [fails,entries]

theorem fails_closed (s : Node) : IsClosed {a | fails a s} := by
  have he : {a | fails a s} =
      ⋂ q ∈ entries s, ⋂ c : ℕ, {a : Tape | covers a q c}ᶜ := by
    ext a
    simp [fails]
  rw [he]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => (one_clopen ..).isOpen.isClosed_compl

theorem unavoidable (h : ∀ a, holds P a → passes T a) {w : Node}
    (hw : floorTree P w) : pending T w := by
  obtain ⟨a,ha,hf⟩ := hw
  intro l hl b hb
  obtain ⟨q,hq,c,_,hc⟩ := h a ha l b hb
  exact hf q (hl hq) c (now hc)

theorem least_tree (P : Sensor) : pending (table P) = floorTree P := by
  funext w
  apply propext
  refine ⟨?_,unavoidable (fun a => inherited (computes P))⟩
  intro h
  by_contra hn
  obtain ⟨b,hb⟩ := (batch_exact P (entries w)).mpr (by
    intro a ha
    by_contra! h'
    exact hn ⟨a,ha,h'⟩)
  exact h _ (List.Subset.refl _) b ((computes P ..).mpr hb)

theorem pending_parent (h : pending T (x :: s)) : pending T s :=
  fun l hl => h l (fun _ hm => by rw [entries]; exact List.mem_cons_of_mem _ (hl hm))

theorem free_width (a : Tape) (s : Node) (hf : fails a s) {m : ℕ}
    (hm : 0 < m) (hk : m ≤ s.length) : ¬exactWidth (points a) m := by
  induction s with
  | nil => simp at hk;omega
  | cons t s ih =>
    rw [List.length_cons] at hk
    by_cases h : m = s.length + 1
    · subst m
      intro hw
      obtain ⟨c,hc⟩ := (all_depths ..).mp hw t
      exact (fails_step.mp hf).1 c hc
    exact ih (fails_step.mp hf).2 (by omega)

end Erdos332.Quota.Law.Fixed.Inspection
