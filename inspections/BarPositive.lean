import BarDominance

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! The quantitative clock works uniformly over supersets of a fixed
enumerable set, whenever the width bound holds on that set. -/
open Primrec
open Nat.Partrec (Code)

def demand (q : Code) (n : ℕ) (u : List ℕ) :=
  (!(decide (left n < n) && approx q (right n) (left n))) || contains u (left n)

theorem pdemand (q : Code) : Primrec₂ (demand q) :=
  to₂ <| Primrec.or.comp
    (Primrec.not.comp (Primrec.and.comp (nat_lt.decide.comp (pleft.comp fst) fst)
      ((papprox q).comp (pright.comp fst) (pleft.comp fst))))
    (pcontains.comp snd (pleft.comp fst))

theorem prescribed {A : Set ℕ} (he : REPred (fun n => n ∈ A)) :
    refutable {a : Tape | A ⊆ points a} := by
  obtain ⟨q,hq⟩ := enumerator he
  refine (standard _).mpr ⟨demand q,pdemand q,fun a => ?_⟩
  constructor
  · intro h n
    rw [demand,Bool.or_eq_true,negated,observed]
    rw [Bool.and_eq_true,decide_eq_true_eq]
    by_cases hn : left n < n ∧ approx q (right n) (left n) = true
    · exact Or.inr ⟨hn.1,h ((tape_reads _ _).mp (correct hq hn.2))⟩
    exact Or.inl hn
  intro h i hi
  obtain ⟨r,hr⟩ := Nat.Partrec.Code.evaln_complete.mp (Part.get_mem ((hq _).mpr hi))
  have hlt : i < Nat.pair i (r+1) := by
    rw [Nat.pair]; split <;> nlinarith
  have hx := h (Nat.pair i (r+1))
  rw [demand,(digits ..).1,(digits ..).2,Bool.or_eq_true,negated,observed,Bool.and_eq_true,decide_eq_true_eq] at hx
  exact (hx.resolve_left (not_not.mpr ⟨hlt,approx_iff.mpr ⟨_,Nat.Partrec.Code.evaln_mono (Nat.le_succ _) hr⟩⟩)).2

theorem wider {A B : Set ℕ} (h : A ⊆ B) {m : ℕ} (hw : exactWidth A m) :
    exactWidth B m := by
  intro z
  obtain ⟨d,hd,hl,hr⟩ := hw z
  refine ⟨d,(mem_iff ..).mpr ?_,hl,hr⟩
  intro N
  obtain ⟨x,y,hx,hy,hX,hY,hd⟩ := (mem_iff ..).mp hd N
  exact ⟨x,y,h hx,h hy,hX,hY,hd⟩

theorem same_clock_supersets {A : Set ℕ} (he : REPred (fun n => n ∈ A)) (i : ℕ) :
    exactWidth A (i+1) ↔
      ∃ g : ℕ → ℕ, Computable g ∧ ∀ B, A ⊆ B → explicit (tape B) i g := by
  constructor
  · intro hw
    let K := {a : Tape | A ⊆ points a}
    obtain ⟨g,hg,hu⟩ := (exact_deadline K i).mp
      ⟨K,prescribed he,fun _ ha => wider ha hw,Set.Subset.rfl⟩
    exact ⟨g,hg,fun B hb => hu _ (by simpa only [K,Set.mem_ofPred_eq,points_tape])⟩
  rintro ⟨g,_,hu⟩
  simpa only [points_tape] using explicit_width (hu _ Set.Subset.rfl)

theorem exact_re {A : Set ℕ} (he : REPred (fun n => n ∈ A)) :
    erdos_332.answer A ↔ HasBoundedGaps (D_A A) := by
  refine ⟨erdos_332 A,?_⟩
  rintro ⟨m,hm,hw⟩
  exact (greatest _).mpr ⟨_,prescribed he,fun _ ha => ⟨m,hm,wider ha hw⟩,
    by simp [points_tape]⟩

end Erdos332.Quota.Law.Fixed.Inspection
