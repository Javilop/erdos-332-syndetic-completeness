import FixEffective

/-! The diagonal input can always be taken co-c.e. and complete for
the nonhalting information, even if the family under attack is empty. -/
namespace Erdos332.Quota.Law.Fixed
set_option autoImplicit false

def combine (R S : Rule) : Rule := fun p n A => R p n A ∨ S p n A

variable {R S : Rule}

theorem combined_up (hr : upward R) (hs : upward S) : upward (combine R S) :=
  fun p n _ _ h => Or.imp (hr p n h) (hs p n h)

theorem combined_local (hr : localRule R) (hs : localRule S) : localRule (combine R S) := by
  intro p n
  obtain ⟨U,hU⟩ := hr p n
  obtain ⟨V,hV⟩ := hs p n
  exact ⟨U+V,fun A B h => or_congr (hU A B (fun i hi => h i (by omega)))
    (hV A B (fun i hi => h i (by omega)))⟩

theorem combined_rel (hr : reliable R) (hs : reliable S) : reliable (combine R S) := by
  intro p A h
  by_cases hh : often fun n => R p n A
  · exact hr p A hh
  unfold often at hh
  push Not at hh
  obtain ⟨N,hN⟩ := hh
  apply hs p
  intro K
  obtain ⟨n,hn,hu⟩ := h (K+N)
  exact ⟨n,by omega,hu.resolve_left (hN n (by omega))⟩

theorem combined_eff (hr : effective R) (hs : effective S) : effective (combine R S) := by
  obtain ⟨r,hcr,hr⟩ := hr
  obtain ⟨s,hcs,hs⟩ := hs
  refine ⟨_,Primrec.or.to_comp.comp hcr hcs,?_⟩
  intro p n l
  rw [Bool.or_eq_true]
  exact or_congr (hr p n l) (hs p n l)

theorem dual_obstruction (hm : upward R) (hl : localRule R) (hs : reliable R)
    (he : effective R) {g : ℕ → ℕ} (hg : Computable g) :
    ∃ A : Set ℕ, negativeExample R g A ∧ projection nonhalting A ∧
      projection A nonhalting ∧ ¬REPred (fun n => n ∈ A) := by
  let E : Library := fun _ => row
  have hv : valid E := fun _ => fixed_rule
  have hc : Computable₂ E := (prow.comp Primrec.snd).to₂.to_comp
  obtain ⟨A,hA,hD,hf,hx⟩ := co_re_obstruction (combined_up hm (frozen_up E))
    (combined_local hl (frozen_local E)) (combined_rel hs (frozen_safe hv))
    (combined_eff he (effective_frozen hc)) hg
  have hw : exactWidth A 1 := by
    intro z
    rw [hD]
    exact ⟨z,Set.mem_univ _,le_rfl,by omega⟩
  have hn : ¬scores row (tape A) 1 := by
    intro hh
    obtain ⟨N,hN⟩ := hf (Nat.pair 0 0)
    obtain ⟨n,hn,hu⟩ := hh N
    apply hN _ hn
    right
    simp only [frozen,(digits 0 0).1,(digits 0 0).2]
    exact hu
  obtain ⟨K,hK⟩ := reduction (tape_reads _) (exact_target hw) hn
  have hp := project_failure hK
  obtain ⟨f,hg',hg''⟩ := preimage_nonhalting hA
  refine ⟨A,⟨hA,hD,?_,hx⟩,hp,hg''.symm ▸ singletons hg' _,fun h => re_member h hp⟩
  intro p
  obtain ⟨N,hN⟩ := hf p
  exact ⟨N,fun n h h' => hN n h (Or.inl h')⟩

end Erdos332.Quota.Law.Fixed
