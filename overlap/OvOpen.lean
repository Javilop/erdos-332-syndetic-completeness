import OvTrace

/-! Each height has a finite positive witness. -/
namespace Erdos332.Overlap
open Finset
noncomputable section
set_option autoImplicit false

theorem sample_open (F : Finset ℕ) (H : ℕ) :
    IsOpen {x : Tape | sample (ones x) H F} := by
  induction F using Finset.induction_on with
  | empty => simp [sample,isOpen_univ]
  | @insert a F _ ih =>
    by_cases ha : H ≤ a
    · have eq : {x : Tape | sample (ones x) H (insert a F)} =
        {x : Tape | x a = true} ∩ {x : Tape | sample (ones x) H F} := by
        ext x
        simp [sample,ones,ha]
      rw [eq]
      exact ((isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply a : Continuous (fun x : Tape => x a))).inter ih
    · have eq : {x : Tape | sample (ones x) H (insert a F)} = ∅ := by
        ext x
        simp [sample,ha]
      rw [eq]; exact isOpen_empty

theorem paid_open (b : ℝ) (H : ℕ) :
    IsOpen {x : Tape | paid (ones x) b H} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨m,u,v,⟨hr,F,hs,hc⟩,ht⟩
  exact ⟨_,fun _ hy => ⟨m,u,v,⟨hr,F,hy,hc⟩,ht⟩,sample_open F H,hs⟩

theorem gdelta (b : ℝ) :
    ∃ U : ℕ → Set Tape, (∀ h, IsOpen (U h)) ∧
        {x : Tape | test (ones x) b} = ⋂ h, U h := by
  refine ⟨fun h => {x : Tape | paid (ones x) b (h+1)},fun _ => paid_open _ _,?_⟩
  ext x
  simp only [Set.mem_iInter,Set.mem_ofPred_eq]
  exact ⟨fun a h => a (h+1) (by omega),fun a h hh => by
    simpa [Nat.sub_add_cancel hh] using a (h-1)⟩

end
end Erdos332.Overlap
