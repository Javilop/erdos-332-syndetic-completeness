import BarClock

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! The quantitative normal form is exact for each bound, with one
clock for all the inputs described by the same hypothesis. -/

theorem effective_class {P : Sensor} (hp : Computable₂ P) :
    refutable {a | holds P a} := by
  let V (e : ℕ) := Denumerable.ofNat (ℕ × List ℕ) e
  have hv : Primrec V := Primrec.ofNat _
  have he : ComputablePred (fun e => P (V e).1 (V e).2 = false) := by
    open Computable in
      exact Computable.computablePred <| Primrec.eq.decide.to_comp.comp
        (hp.comp (fst.comp hv.to_comp) (snd.comp hv.to_comp)) (const false)
  obtain ⟨q,hq⟩ := enumerator (A := {e | P (V e).1 (V e).2 = false}) he.to_re
  refine ⟨q,fun a => ?_⟩
  unfold lists at hq
  simp only [holds,hq,V,Denumerable.ofNat_encode,Set.mem_ofPred_eq,Bool.not_eq_false]

theorem exact_deadline (L : Set Tape) (i : ℕ) :
    (∃ K : Set Tape, refutable K ∧ (∀ a ∈ K, exactWidth (points a) (i+1)) ∧ L ⊆ K) ↔
      ∃ g : ℕ → ℕ, Computable g ∧ ∀ a ∈ L, explicit a i g := by
  constructor
  · rintro ⟨K,hk,hw,hl⟩
    obtain ⟨P,hp,he⟩ := (standard _).mp hk
    obtain ⟨g,hg,hu⟩ := endpoint hp (fun a ha => hw a ((he a).mpr ha))
    exact ⟨g,hg,fun a ha => hu a ((he a).mp (hl ha))⟩
  rintro ⟨g,hg,hu⟩
  exact ⟨_,effective_class (cdue i hg),fun a ha => explicit_width ((due_iff ..).mp ha),
    fun a ha => (due_iff ..).mpr (hu a ha)⟩

theorem single (a : Tape) (i : ℕ) :
    (∃ K : Set Tape, refutable K ∧ (∀ d ∈ K, exactWidth (points d) (i+1)) ∧ a ∈ K) ↔
      ∃ g : ℕ → ℕ, Computable g ∧ explicit a i g := by
  simpa only [Set.singleton_subset_iff,Set.forall_mem_singleton] using
    exact_deadline {a} i

theorem fixed_receives {K : Set Tape} (hk : refutable K) {i : ℕ}
    (hw : ∀ a ∈ K, exactWidth (points a) (i+1)) :
    ∃ k, ∀ t ≥ k, ∀ a ∈ K, hit a (i+1) t := by
  obtain ⟨g,hg,hu⟩ := (exact_deadline K i).mp ⟨K,hk,hw,Set.Subset.rfl⟩
  obtain ⟨k,h⟩ := dominates hg
  refine ⟨k,fun t ht a ha => ?_⟩
  obtain ⟨c,hc,hw'⟩ := (one ..).mp (hu a ha t)
  exact ⟨c,h t ht c hc,now hw'⟩

end Erdos332.Quota.Law.Fixed.Inspection
