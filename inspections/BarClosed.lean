import BarReverse

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! All effectively closed conditions are included. A program may
reject a prefix at any later time and need not halt on accepted ones. -/
open Nat.Partrec (Code)
open Primrec

def refutable (K : Set Tape) :=
  ∃ q : Code, ∀ a, a ∈ K ↔
    ∀ n : ℕ, ¬ (q.eval (Encodable.encode (n,snapshot a n))).Dom

def bounded (q : Code) (n : ℕ) (u : List ℕ) :=
  !approx q (right n) (Encodable.encode (left n,snapshot (contains u) (left n)))

theorem pbounded (q : Code) : Primrec₂ (bounded q) :=
  to₂ <| Primrec.not.comp ((papprox q).comp (pright.comp fst) (Primrec.encode.comp
    (pair (pleft.comp fst) (psnapshot.comp snd (pleft.comp fst)))))

theorem left_small (n : ℕ) : left n ≤ n := Nat.unpair_left_le n

theorem truncate (q : Code) (a : Tape) :
    holds (bounded q) a ↔
      ∀ n : ℕ, ¬ (q.eval (Encodable.encode (n,snapshot a n))).Dom := by
  constructor
  · intro h n hn
    obtain ⟨s,hs⟩ := Nat.Partrec.Code.evaln_complete.mp (Part.get_mem hn)
    have ht := h (Nat.pair n s)
    rw [bounded,subtape a (left_small _),(digits ..).1,(digits ..).2,negated] at ht
    exact ht (approx_iff.mpr ⟨_,hs⟩)
  intro h i
  rw [bounded,subtape a (left_small _),negated]
  intro hx
  obtain ⟨u,hu⟩ := approx_iff.mp hx
  exact h _ (Nat.Partrec.Code.evaln_sound hu).choose

theorem standard (K : Set Tape) :
    refutable K ↔ ∃ P : Sensor, Primrec₂ P ∧ ∀ a, a ∈ K ↔ holds P a := by
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨bounded q,pbounded q,fun a => (hq a).trans (truncate q a).symm⟩
  rintro ⟨P,hp,h⟩
  let V (e : ℕ) := Denumerable.ofNat (ℕ × List ℕ) e
  have hv : Primrec V := Primrec.ofNat _
  have he : ComputablePred (fun e => P (V e).1 (V e).2 = false) :=
    (Primrec.eq.comp (hp.comp (fst.comp hv) (snd.comp hv)) (const false)).computablePred
  obtain ⟨q,hq⟩ := enumerator (A := {e | P (V e).1 (V e).2 = false}) he.to_re
  refine ⟨q,fun a => ?_⟩
  unfold lists at hq
  simp only [h,holds,hq,V,Denumerable.ofNat_encode,Set.mem_ofPred_eq,Bool.not_eq_false]

theorem greatest (A : Set ℕ) :
    erdos_332.answer A ↔ ∃ K : Set Tape, refutable K ∧
      (∀ a ∈ K, HasBoundedGaps (D_A (points a))) ∧ tape A ∈ K := by
  rw [normal_form]
  constructor
  · rintro ⟨P,hp,hs,h⟩
    exact ⟨{a | holds P a},(standard _).mpr ⟨P,hp,fun _ => Iff.rfl⟩,hs,h⟩
  rintro ⟨K,hk,hs,h⟩
  obtain ⟨P,hp,hu⟩ := (standard _).mp hk
  exact ⟨P,hp,fun a ha => hs a ((hu a).mpr ha),(hu _).mp h⟩

end Erdos332.Quota.Law.Fixed.Inspection
