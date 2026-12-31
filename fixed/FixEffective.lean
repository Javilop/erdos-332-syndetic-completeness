import FixCompose

/-! The maximal class contains every c.e. set, without requiring the
index of any enumeration as part of the sampling procedure. -/
namespace Erdos332.Quota.Law.Fixed
open Nat.Partrec (Code)
open Denumerable
set_option autoImplicit false

abbrev Receipt := ℕ × ℕ × List ℕ

def checkReceipt (P : Readout) (q : Code) (e j : ℕ) :=
  let v := ofNat Receipt j
  P (e,v.1,v.2.2) && v.2.2.all (approx q v.2.1)

theorem pcheckReceipt {P : Readout} (hp : Primrec P) (q : Code) :
    Primrec₂ (checkReceipt P q) := by
  open Primrec in
    have hu : Primrec (fun p : ℕ × ℕ => Denumerable.ofNat Receipt p.2) :=
      (Primrec.ofNat _).comp snd
    have hv : Primrec (fun p : ℕ × ℕ => (Denumerable.ofNat Receipt p.2).2.2) :=
      snd.comp (snd.comp hu)
    exact to₂ <| Primrec.and.comp (hp.comp (pair fst (pair (fst.comp hu) hv)))
      (list_all hv (((papprox q).comp ((fst.comp (snd.comp hu)).comp fst) snd).to₂))

theorem receipt_iff {q : Code} {A : Set ℕ} (hq : lists q A) (P : Readout) (e : ℕ) :
    (∃ j, checkReceipt P q e j = true) ↔ ∃ c l, asSet l ⊆ A ∧ P (e,c,l) = true := by
  constructor
  · rintro ⟨j,hj⟩
    simp only [checkReceipt,Bool.and_eq_true,List.all_eq_true] at hj
    exact ⟨_,_,fun n hn => (tape_reads A n).mp (correct hq (hj.2 n hn)),hj.1⟩
  rintro ⟨c,l,hl,hp⟩
  obtain ⟨r,hr⟩ := overList hq l
  refine ⟨Encodable.encode (c,r,l),?_⟩
  simp only [checkReceipt,ofNat_encode,Bool.and_eq_true,List.all_eq_true]
  exact ⟨hp,fun n hn => (hr n hn).trans ((tape_reads A n).mpr (hl hn))⟩

theorem re_closed {A B : Set ℕ} (ha : REPred (fun n => n ∈ A)) (hb : projection B A) :
    REPred (fun n => n ∈ B) := by
  obtain ⟨q,hq⟩ := enumerator ha
  obtain ⟨P,hp,h⟩ := hb
  exact (re_search (pcheckReceipt hp q).to_comp).of_eq fun e =>
    (receipt_iff hq P e).trans (h e).symm

theorem non_re : ¬REPred (fun n => n ∈ nonhalting) := by
  intro h
  apply ComputablePred.halting_problem_not_re 0
  have hh : REPred (fun q : Code => Encodable.encode q ∈ nonhalting) := by
    unfold REPred at h ⊢
    exact h.comp Primrec.encode.to_comp
  exact hh.of_eq (fun q => by simp [nonhalting,stops])

theorem re_member {A : Set ℕ} (ha : REPred (fun n => n ∈ A)) : A ∈ maximal :=
  fun hp => non_re (re_closed ha hp)

theorem universal {A : Set ℕ} :
    (capturable {B | projection B A} ↔ A ∈ maximal) ∧
    (exactOn {B | projection B A} ↔ A ∈ maximal) :=
  classification (C := {B | projection B A}) (fun _ hp _ hq => projection_trans hp hq)

end Erdos332.Quota.Law.Fixed
