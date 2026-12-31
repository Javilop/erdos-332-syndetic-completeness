import FixSharp

/-! The impossibility theorem applies in particular to uniformly
computable libraries of fixed panels without size or overlap restrictions. -/
namespace Erdos332.Quota.Law.Fixed
set_option autoImplicit false

theorem finite_tape (l : List ℕ) : contains l = tape (asSet l) := by
  funext n
  exact Bool.eq_iff_iff.mpr ((contains_mem l n).trans (tape_reads _ n).symm)

def tryPanel (q : List ℕ × ℕ × Panel) : Bool := test (contains q.1) q.2.1 q.2.2
theorem ptryPanel : Primrec tryPanel := by
  open Primrec in
    have hm : Primrec (fun q : (List ℕ × ℕ × Panel) × Cell => q.1.2.1) :=
      fst.comp (snd.comp fst)
    have hc := (pcount pcontains).comp (fst.comp fst) (snd (α := List ℕ × ℕ × Panel))
    have hr : Primrec (fun q : (List ℕ × ℕ × Panel) × Cell => price q.1.2.1) :=
      nat_max.comp (const 1) hm
    exact list_all (snd.comp snd) <| to₂ <|
      nat_le.decide.comp (nat_mul.comp (succ.comp hm) (list_length.comp snd))
        (nat_mul.comp (nat_mul.comp (const 2) hr) hc)

theorem effective_frozen {E : Library} (he : Computable₂ E) : effective (frozen E) := by
  let b : Readout := fun q => tryPanel (q.2.2,right q.1 + 1,E (left q.1) q.2.1)
  refine ⟨b,?_,?_⟩
  · open Computable in
      exact ptryPanel.to_comp.comp <| pair (snd.comp snd) <| pair
        ((Primrec.succ.comp pright).to_comp.comp fst)
        (he.comp (pleft.to_comp.comp fst) (fst.comp snd))
  intro p n l
  simp only [b,tryPanel,finite_tape,test_iff,frozen]

theorem library_fails {E : Library} (hv : valid E) (he : Computable₂ E)
    {g : ℕ → ℕ} (hg : Computable g) :
    ∃ A : Set ℕ, REPred (fun n => n ∉ A) ∧ D_A A = Set.univ ∧
      (∀ i, ¬majorityAt (E i) (tape A)) ∧
      ∃ x, A = harvest x ∧ ∀ j, floorAt g j (footprint x j) ≤ x j := by
  obtain ⟨A,hc,hD,hf,hx⟩ := co_re_obstruction (frozen_up E) (frozen_local E)
    (frozen_safe hv) (effective_frozen he) hg
  refine ⟨A,hc,hD,?_,hx⟩
  rintro i ⟨p,hp,h⟩
  obtain ⟨N,hN⟩ := hf (Nat.pair i (p-1))
  obtain ⟨n,hn,hw⟩ := h N
  apply hN n hn
  unfold frozen
  rw [(digits _ _).1,(digits _ _).2,Nat.sub_add_cancel hp]
  exact hw

theorem row_fails (g : ℕ → ℕ) (hg : Computable g) :
    ∃ A : Set ℕ, REPred (fun n => n ∉ A) ∧ D_A A = Set.univ ∧
      ¬majorityAt row (tape A) ∧ ¬REPred (fun n => n ∈ A) ∧
      (∃ K, searchHalt (tape A) 1 K) ∧
      ∃ x, A = harvest x ∧ ∀ j, floorAt g j (footprint x j) ≤ x j := by
  obtain ⟨A,hc,hD,hf,hx⟩ := library_fails (E := fun _ => row) (fun _ => fixed_rule)
    ((prow.comp Primrec.snd).to₂.to_comp) hg
  have hw : exactWidth A 1 := by
    intro z
    rw [hD]
    exact ⟨z,Set.mem_univ _,le_rfl,by omega⟩
  have hn : ¬scores row (tape A) 1 := fun h => hf 0 ⟨1,by decide,h⟩
  exact ⟨A,hc,hD,hf 0,fun h => hn (coverage h (exact_target hw)),
    reduction (tape_reads _) (exact_target hw) hn,hx⟩

end Erdos332.Quota.Law.Fixed
