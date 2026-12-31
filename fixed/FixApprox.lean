import FixBank
import LawChoice

/-! Obtain positive finite evidence by bounded computation. We do not
assume a stopping certificate for the complement of an input. -/
namespace Erdos332.Quota.Law.Fixed
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Primrec
set_option autoImplicit false

def approx (q : Code) (r i : ℕ) := (evaln r q i).isSome
def lists (q : Code) (A : Set ℕ) : Prop := ∀ i, (eval q i).Dom ↔ i ∈ A

theorem enumerator {A : Set ℕ} (h : REPred (fun i => i ∈ A)) : ∃ q, lists q A := by
  unfold REPred at h
  have H := h.map ((Computable.const (0 : ℕ)).to₂)
  obtain ⟨q,hq⟩ := exists_code.mp (Partrec.nat_iff.mp H)
  refine ⟨q,fun i => ?_⟩
  rw [hq]
  simp [Part.dom_iff_mem]

theorem approx_iff {q : Code} {i r : ℕ} :
    approx q r i = true ↔ ∃ x, x ∈ evaln r q i := by
  unfold approx
  cases evaln r q i <;> simp

variable {q : Code} {A : Set ℕ}

theorem correct (hq : lists q A) {r i : ℕ} (hr : approx q r i = true) :
    tape A i = true := by
  obtain ⟨x,hx⟩ := approx_iff.mp hr
  exact (tape_reads _ _).mpr ((hq i).mp (evaln_sound hx).choose)

theorem eventually_right (hq : lists q A) (i : ℕ) :
    ∃ r, ∀ s ≥ r, approx q s i = tape A i := by
  by_cases hi : i ∈ A
  · obtain ⟨r,xr⟩ := evaln_complete.mp (Part.get_mem ((hq i).mpr hi))
    refine ⟨r,fun s hs => ?_⟩
    rw [(tape_reads _ _).mpr hi]
    exact approx_iff.mpr ⟨_,evaln_mono hs xr⟩
  refine ⟨0,fun r _ => Bool.eq_iff_iff.mpr ⟨correct hq,?_⟩⟩
  intro ht
  exact (hi ((tape_reads _ _).mp ht)).elim

theorem overList (hq : lists q A) (L : Cell) :
    ∃ r, ∀ i ∈ L, approx q r i = tape A i := by
  choose time ht using eventually_right hq
  obtain ⟨r,hr⟩ := (L.finite_toSet.image time).bddAbove
  exact ⟨r,fun i hi => ht i r (hr ⟨i,hi,rfl⟩)⟩

theorem count_le (hq : lists q A) (s : Cell) (r : ℕ) :
    count (approx q r) s ≤ count (tape A) s := by
  induction s with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [count,count]
    apply Nat.add_le_add _ ih
    unfold bit
    split
    next hx => rw [ite_eq_left (correct hq hx)]
    exact Nat.zero_le _

theorem at_stage (hq : lists q A) {R : Panel} {m : ℕ} :
    wins (tape A) m R ↔ ∃ r, test (approx q r) m R = true := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := overList hq R.flatten
    exact ⟨r,(test_same m R hr).trans ((test_iff _ _ _).mpr h)⟩
  rintro ⟨r,h⟩ s hs
  exact le_trans ((test_iff _ _ _).mp h _ hs) (Nat.mul_le_mul_left _ (count_le hq _ _))

end Erdos332.Quota.Law.Fixed
