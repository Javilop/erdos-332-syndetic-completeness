import BarPrimitive

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! A primitive recursive inspection is itself checked by a single
primitive recursive test on each initial segment. -/
open Primrec
open Denumerable

def item (n : ℕ) := Denumerable.ofNat Batch (left n)
def readPlan (T : Plan) (n : ℕ) (u : List ℕ) :=
  (!(T (item n) (right n))) ||
    inspect (snapshot (contains u) (right n)) (item n) (right n)

theorem preadPlan {T : Plan} (ht : Primrec₂ T) : Primrec₂ (readPlan T) := by
  have hi : Primrec item := (Primrec.ofNat _).comp pleft
  have hw : Primrec (fun p : ℕ × List ℕ =>
      inspect (snapshot (contains p.2) (right p.1)) (item p.1) (right p.1)) :=
    pinspect.comp (pair (psnapshot.comp snd (pright.comp fst))
      (pair (hi.comp fst) (pright.comp fst)))
  exact (Primrec.or.comp ((Primrec.not.comp (ht.comp hi pright)).comp fst) hw).to₂

theorem read_one (T : Plan) (a : Tape) (n : ℕ) :
    readPlan T n (snapshot a n) = true ↔
      (T (item n) (right n) = true → success a (item n) (right n)) := by
  have hn : right n ≤ n := Nat.unpair_right_le n
  simp only [readPlan,subtape a hn,Bool.or_eq_true,negated,inspection]
  exact Classical.or_iff_not_imp_left.trans (by simp)

theorem reads_plan (T : Plan) (a : Tape) :
    holds (readPlan T) a ↔ passes T a := by
  refine ⟨?_,fun h n => (read_one ..).mpr (h _ _)⟩
  intro h l b
  have he := (read_one ..).mp (h (Nat.pair (Encodable.encode l) b))
  rwa [item,(digits ..).1,ofNat_encode,(digits ..).2] at he

theorem normal_form (A : Set ℕ) :
    erdos_332.answer A ↔ ∃ P : Sensor, Primrec₂ P ∧ secure P ∧ holds P (tape A) := by
  constructor
  · rintro ⟨T,ht,hs,h⟩
    exact ⟨readPlan T,preadPlan ht,
      fun a ha => enough hs ((reads_plan T a).mp ha),(reads_plan ..).mpr h⟩
  rintro ⟨P,hp,hs,h⟩
  exact ⟨table P,ptable hp,(normal (computes P)).mp hs,inherited (computes P) h⟩

end Erdos332.Quota.Law.Fixed.Inspection
