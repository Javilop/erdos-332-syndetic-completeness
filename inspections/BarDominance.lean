import BarExact

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! A single schedule works for a whole closed hypothesis. An
existential finite certificate just selects one row of this construction. -/
open Computable

theorem same_schedule (L : Set Tape) :
    (∃ K : Set Tape, refutable K ∧ (∀ a ∈ K, HasBoundedGaps (D_A (points a))) ∧ L ⊆ K) ↔
      ∃ T : Plan, Primrec₂ T ∧ stops T ∧ ∀ a ∈ L, passes T a := by
  constructor
  · rintro ⟨K,hk,hs,hl⟩
    obtain ⟨P,hp,he⟩ := (standard _).mp hk
    refine ⟨table P,ptable hp,(normal (computes P)).mp ?_,fun a ha =>
      inherited (computes P) ((he _).mp (hl ha))⟩
    exact fun a ha => hs a ((he _).mpr ha)
  rintro ⟨T,ht,hs,hl⟩
  exact ⟨{a | passes T a},(standard _).mpr ⟨readPlan T,preadPlan ht,
    fun a => (reads_plan T a).symm⟩,fun _ => enough hs,hl⟩

theorem row_class {R : Rule} (he : effective R) (hp : atPrefix R) (i : ℕ) :
    refutable {a | ∀ n, R i n (points a)} := by
  obtain ⟨b,hb,h⟩ := he
  let P : Sensor := fun n u => b (i,n,u)
  have hc : Computable₂ P := to₂ (hb.comp (pair (const i) Computable.id))
  have hm (a : Tape) (n : ℕ) : P n (snapshot a n) = true ↔ R i n (points a) := by
    refine (h i n _).trans (hp i n _ _ ?_)
    intro j hj
    exact (snapshot_mem ..).trans (and_iff_right hj)
  have ht : {a | ∀ n, R i n (points a)} = {a | holds P a} := by
    ext a
    simp only [Set.mem_ofPred_eq,holds,hm]
  rw [ht]
  exact effective_class hc

theorem full_scope {R : Rule} (he : effective R) (hp : atPrefix R) :
    safeClosed R ↔ ∀ i, ∃ T : Plan, Primrec₂ T ∧ stops T ∧
      ∀ A, (∀ n, R i n A) → passes T (tape A) := by
  constructor
  · intro hs i
    let L := {a | ∀ n, R i n (points a)}
    obtain ⟨T,ht,hb,hu⟩ := (same_schedule L).mp
      ⟨L,row_class he hp i,fun a ha => hs _ ⟨i,ha⟩,Set.Subset.rfl⟩
    exact ⟨T,ht,hb,fun A ha => hu _ (by simpa only [L,Set.mem_ofPred_eq,points_tape])⟩
  rintro h A ⟨i,hi⟩
  obtain ⟨T,ht,hb,hu⟩ := h i
  exact erdos_332 A ⟨T,ht,hb,hu _ hi⟩

theorem decidable_class {A : Set ℕ} (hc : Computable (tape A)) :
    refutable {tape A} := by
  let P : Sensor := fun n u => decide (u = snapshot (tape A) n)
  have hs : Computable (snapshot (tape A)) := by
    let f (_ : ℕ) (p : ℕ × List ℕ) :=
      if tape A p.1 then p.1 :: p.2 else p.2
    have hb : Primrec (fun p : Bool × ℕ × List ℕ => if p.1 then p.2.1 :: p.2.2 else p.2.2) := by
      open Primrec in
        exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
          (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp Primrec.snd)
    have hf : Computable₂ f := to₂ <| hb.to_comp.comp (pair (hc.comp (fst.comp snd)) snd)
    exact nat_rec Computable.id (const []) hf
  have hp : Computable₂ P := to₂ <| Primrec.eq.decide.to_comp.comp snd (hs.comp fst)
  have he : {tape A} = {a | holds P a} := by
    ext a
    simp only [Set.mem_singleton_iff,Set.mem_ofPred_eq,holds,P,decide_eq_true_eq]
    refine ⟨fun h _ => by rw [h],fun h => funext fun n => Bool.eq_iff_iff.mpr ?_⟩
    have hh := congrArg (fun l : List ℕ => n ∈ l) (h (n+1))
    simpa only [snapshot_mem,Nat.lt_succ_self,true_and] using (Iff.of_eq hh)
  rw [he]
  exact effective_class hp

theorem strictly_beyond {R : Rule} (he : effective R) (hp : atPrefix R)
    (hs : safeClosed R) (g : ℕ → ℕ) (hg : Computable g) :
    (∀ A, acceptsClosed R A → erdos_332.answer A) ∧
    ∃ A : Set ℕ, Computable (tape A) ∧ D_A A = Set.univ ∧
      erdos_332.answer A ∧ ¬acceptsClosed R A ∧
      ∃ x, A = harvest x ∧ ∀ j, floorAt g j (footprint x j) ≤ x j := by
  constructor
  · rintro A ⟨i,hi⟩
    obtain ⟨T,ht,hb,hu⟩ := (full_scope he hp).mp hs i
    exact ⟨T,ht,hb,hu _ hi⟩
  obtain ⟨A,hc,hD,hn,hg'⟩ := diagonal hs he hp hg
  refine ⟨A,hc,hD,(greatest A).mpr ⟨_,decidable_class hc,?_,rfl⟩,hn,hg'⟩
  rintro a (rfl : a = tape A)
  rw [points_tape,hD]
  exact ⟨1,by decide,fun z => ⟨z,Set.mem_univ _,le_rfl,by omega⟩⟩

end Erdos332.Quota.Law.Fixed.Inspection
