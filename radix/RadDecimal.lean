import RadCode

/-! The four-priority example uses four decimal choices per place, always including 0 and 9. -/
namespace Erdos332.Radix
open Erdos332.Orbit
set_option autoImplicit false

namespace Decimal

def mask (i : Fin 4) : Mask :=
  match i.val with
  | 0 => ⟨10,{0,2,4,9},by decide,by decide,by decide⟩
  | 1 => ⟨10,{0,3,5,9},by decide,by decide,by decide⟩
  | 2 => ⟨10,{0,1,4,9},by decide,by decide,by decide⟩
  | _ => ⟨10,{0,1,2,9},by decide,by decide,by decide⟩

set_option maxHeartbeats 1400000 in
theorem table (i : Fin 4) : ((mask i).C = true ↔ i.val < 3) ∧
    ((mask i).U = true ↔ i.val = 0) ∧ ((mask i).J = true ↔ 2 ≤ i.val) ∧
    (mask i).radix = 10 ∧ (mask i).digits.card = 4 ∧ 9 ∈ (mask i).digits := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> decide

def input (w : ℕ → Fin 4) := code (mask ∘ w)

theorem parity (w : ℕ → Fin 4) :
    HasBoundedGaps (D_A (input w).cantor) ↔
      (Beyond (fun i => (w i).val < 3) ∧ Often (fun i => 2 ≤ (w i).val)) ∨
      Beyond (fun i => (w i).val = 0) := by
  have hc : (input w).C = (fun i => (w i).val < 3) :=
    funext fun i => propext ((code_C _ i).trans (table (w i)).1)
  have hu : (input w).U = (fun i => (w i).val = 0) :=
    funext fun i => propext ((code_U _ i).trans (table (w i)).2.1)
  have hj : (input w).J = (fun i => 2 ≤ (w i).val) :=
    funext fun i => propext ((code_J _ i).trans (table (w i)).2.2.1)
  rw [System.classify,hc,hu,hj]

end Decimal

end Erdos332.Radix
