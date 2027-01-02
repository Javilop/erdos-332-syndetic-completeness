import RayCheck

/-! No quantifier choosing a gap bound is needed. -/
noncomputable section
namespace Erdos332.Rays
open Set
open scoped Classical
set_option autoImplicit false

theorem finite_open (B : Table) (r : ℕ) (u : ℝ) (l : ℕ) (E : Finset ℕ) :
    IsOpen {x : Tape | present (ones x) B r u l E} := by
  induction l with
  | zero =>
    have h : {x : Tape | present (ones x) B r u 0 E} = univ :=
      eq_univ_of_forall (fun _ _ ht hl _ => by omega)
    rw [h]
    exact isOpen_univ
  | succ l ih =>
    have h : {x : Tape | present (ones x) B r u (l+1) E} =
        {x : Tape | present (ones x) B r u l E} ∩
        {x : Tape | l+1 ∈ E ∨ x (mark B r u (l+1)) = true} := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff]
      constructor
      · intro hx
        refine ⟨fun t ht hl => hx t ht (by omega), or_iff_not_imp_left.mpr ?_⟩
        exact hx _ (by omega) le_rfl
      · rintro ⟨hx,h⟩ t ht hl he
        by_cases q : t = l+1
        · subst t
          exact h.resolve_left he
        · exact hx _ ht (by omega) he
    rw [h]
    refine ih.inter ?_
    by_cases hm : l+1 ∈ E
    · simp [hm]
    · simp only [hm, false_or]
      exact (isOpen_discrete ({true} : Set Bool)).preimage
        (continuous_apply _ : Continuous (fun x : Tape => x (mark B r u (l+1))))

theorem check_open (B : Table) (h : ℕ) :
    IsOpen {x : Tape | check (ones x) B h} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨r,m,u,v,E,F,h₁,h₂,h₃,h₄,h₅,pa,pb⟩
  refine ⟨_,?_,(finite_open B r u (h*m) E).inter (finite_open B r v (h*m) F),pa,pb⟩
  exact fun _ z => ⟨r,m,u,v,E,F,h₁,h₂,h₃,h₄,h₅,z.1,z.2⟩

theorem gdelta (B : Table) :
    ∃ U : ℕ → Set Tape, (∀ h, IsOpen (U h)) ∧
        {x : Tape | passes (ones x) B} = ⋂ h, U h := by
  refine ⟨fun h => {x | check (ones x) B (h+1)}, fun h => check_open B (h+1),?_⟩
  ext x
  simp only [mem_iInter,mem_ofPred_eq]
  exact ⟨fun a h => a (h+1) (by omega),fun a h hh => by
    simpa [Nat.sub_add_cancel hh] using a (h-1)⟩

end Erdos332.Rays
