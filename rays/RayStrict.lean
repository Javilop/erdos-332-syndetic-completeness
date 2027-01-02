import RayOpen
import Diagonal

/-! Strictness is on the full input space. No claim concerns the complexity
of setting a particular bound in advance. -/
namespace Erdos332.Rays
open Set
open scoped Classical
set_option autoImplicit false

theorem pi_of_gdelta {P : Set Tape} (hp : ∃ U : ℕ → Set Tape,
    (∀ n, IsOpen (U n)) ∧ P = ⋂ n, U n) : PiThree P := by
  obtain ⟨U,hu,rfl⟩ := hp
  let V (m n : ℕ) := {x : Tape | ¬inside (U m) n x}
  have vo : ∀ m n, IsOpen (V m n) := by
    intro m n
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    refine ⟨_,?_,cylinder_open n x,fun _ _ => rfl⟩
    exact fun y hy hy' => hx ((inside_iff hy le_rfl).mpr hy')
  refine ⟨V,vo,fun x => ?_⟩
  rw [mem_compl_iff, mem_iInter, not_forall]
  refine exists_congr fun m => ⟨?_,?_⟩
  · intro hn n hyes
    exact hn (hyes x (fun _ _ => rfl))
  · intro hno hyes
    obtain ⟨n,hn⟩ := has_prefix (hu m) hyes
    exact hno n hn

theorem strict_drop (B : Table) :
    (∃ U : ℕ → Set Tape, (∀ h, IsOpen (U h)) ∧
        {x : Tape | passes (ones x) B} = ⋂ h, U h) ∧
    ¬ (∃ U : ℕ → Set Tape, (∀ h, IsOpen (U h)) ∧ locus = ⋂ h, U h) :=
  ⟨gdelta B,fun h => not_pi_locus (pi_of_gdelta h)⟩

end Erdos332.Rays
