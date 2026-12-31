import FixSearch
import FixBound

/-! No oracle or index for the input is supplied to the predetermined test.
An index is used only in proving that a failure of completeness is impossible. -/
namespace Erdos332.Quota.Law.Fixed
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Denumerable
set_option autoImplicit false

theorem notime {f : ℕ → ℕ} (h : Computable f)
    (hdec : ∀ e, stops e ↔ seen e (f e) = true) : False := by
  apply ComputablePred.halting_problem 0
  have hc : Computable (fun e => seen e (f e)) := pseen.to_comp.comp Computable.id h
  refine ComputablePred.computable_iff.mpr ⟨_,hc.comp (@Primrec.encode Code _).to_comp,?_⟩
  funext q
  apply propext
  have hv := hdec (Encodable.encode q)
  simpa only [stops,ofNat_encode] using hv

theorem computable_choice {a : Tape} {m : ℕ}
    (h : ∃ f : ℕ → ℕ, Computable f ∧ ∀ t, wins a m (bank (t+1) (f t))) :
    scores row a m := by
  obtain ⟨f,hf,hw⟩ := h
  by_contra hn
  obtain ⟨K,hK⟩ := missed hn
  have hb : Computable (fun e : ℕ => f (e+K)) :=
    hf.comp (Primrec.nat_add.comp Primrec.id (Primrec.const K)).to_comp
  exact notime hb fun e => hK (e+K+1) (by omega) _ (hw (e+K)) e (by omega)

variable {A : Set ℕ} {m : ℕ}

theorem coverage (hc : REPred (fun i => i ∈ A)) (ha : target A m) :
    scores row (tape A) m := by
  obtain ⟨q,hq⟩ := enumerator hc
  exact computable_choice (bound hq ha)

theorem exact_re (hc : REPred (fun i => i ∈ A)) (hm : 0 < m) :
    (scores row (tape A) m ↔ exactWidth A m) ∧
    (clears row (tape A) m ↔ exactWidth A m) := by
  have hf := fixed_sound (tape_reads A) hm
  have hg (hw : exactWidth A m) := coverage hc (exact_target hw)
  exact ⟨⟨fun h => hf (widen hm h),hg⟩,hf,fun h => widen hm (hg h)⟩

theorem criterion_re (hc : REPred (fun i => i ∈ A)) :
    majorityAt row (tape A) ↔ HasBoundedGaps (D_A A) := by
  refine ⟨fixed_rule A,?_⟩
  rintro ⟨m,hm,hw⟩
  exact ⟨m,hm,(exact_re hc hm).1.mpr hw⟩

end Erdos332.Quota.Law.Fixed
