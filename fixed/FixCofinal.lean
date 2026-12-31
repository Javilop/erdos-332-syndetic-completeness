import FixEnvelope

/-! The lower-limit version works at all sufficiently large depths.
The actual input is never supplied to a program in the envelope. -/
namespace Erdos332.Quota.Law.Fixed
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Denumerable
set_option autoImplicit false

theorem code_for {f : ℕ → ℕ} (hf : Computable f) : ∃ q : Code, ∀ t,
    f t ∈ eval q (Nat.pair t 0) := by
  have hc := (hf.comp pleft.to_comp).partrec
  obtain ⟨q,hq⟩ := exists_code.mp (Partrec.nat_iff.mp hc)
  refine ⟨q,fun t => ?_⟩
  rw [hq]
  change f t ∈ Part.some (f (left (Nat.pair t 0)))
  rw [(digits ..).1]
  exact Part.mem_some _

theorem grant {q : Code} {t j y c : ℕ} (he : Encodable.encode q ≤ t)
    (hj : j ≤ tickets t) (hy : y ∈ eval q (Nat.pair t j)) (hc : c ≤ y) :
    issued t c :=
  Or.inr (Or.inr ⟨Encodable.encode q,he,j,hj,y,by rwa [ofNat_encode],hc⟩)

theorem dominates {f : ℕ → ℕ} (hf : Computable f) :
    ∃ k, ∀ t ≥ k, ∀ c ≤ f t, issued t c := by
  obtain ⟨q,hq⟩ := code_for hf
  exact ⟨Encodable.encode q,fun t ht _ hc => grant ht (Nat.zero_le _) (hq t) hc⟩

variable {A : Set ℕ} {a : Tape} {m : ℕ}

theorem dominated (f : ℕ → ℕ) (hf : Computable f)
    (hw : ∀ t, ∃ c ≤ f t, wins a m (bank (t+1) c)) : lower a m := by
  obtain ⟨k,hk⟩ := dominates hf
  refine ⟨k,fun t ht => ?_⟩
  obtain ⟨c,hc,hw'⟩ := hw t
  exact ⟨c,hk t ht c hc,hw'⟩

theorem lower_re (ha : REPred (fun n => n ∈ A)) (h : target A m) : lower (tape A) m := by
  obtain ⟨q,hq⟩ := enumerator ha
  obtain ⟨f,hf,hw⟩ := bound hq h
  exact dominated f hf fun t => ⟨_,le_rfl,hw t⟩

theorem upper_infinite (ha : reads a A) (h : upper a m) : A.Infinite := by
  intro hf
  obtain ⟨C,hC⟩ := hf.bddAbove
  obtain ⟨t,ht,c,_,hw⟩ := h C
  obtain ⟨hs,hl,hk⟩ := bank_shape (t+1) c
  obtain ⟨s,hm⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < (bank (t+1) c).length)
  have he : ∀ i ∈ s, a i = (fun _ => false) i := by
    intro i hi
    have hu := hs.1 i (List.mem_flatten.mpr ⟨s,hm,hi⟩)
    exact Bool.eq_false_iff.mpr (fun hh => (not_lt_of_ge (hC ((ha i).mp hh))) (by omega))
  have hz : count a s = 0 := by
    rw [count_same _ he]
    clear he hm
    induction s with
    | nil => rfl
    | cons i l ih => simp [count,bit,ih]
  have hx := hk s hm
  have hy := hw s hm
  unfold atLevel at hy
  rw [hz,Nat.mul_zero] at hy
  exact (not_lt_of_ge hy) (Nat.mul_pos (Nat.succ_pos _) (by omega))

theorem exact_re_limits (hc : REPred (fun n => n ∈ A)) (m : ℕ) :
    (lower (tape A) m ↔ target A m) ∧ (upper (tape A) m ↔ target A m) := by
  have hh (h : upper (tape A) m) : target A m :=
    ⟨upper_infinite (tape_reads _) h,fun hm => upper_bound (tape_reads _) hm h⟩
  exact ⟨⟨fun h => hh (upper_of_lower h),lower_re hc⟩,
    hh,fun h => upper_of_lower (lower_re hc h)⟩

end Erdos332.Quota.Law.Fixed
