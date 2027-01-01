import MixCode

/-! Every ordinary difference is present for every directive. Recurrence detects arbitrarily late switches to the reflected mask. -/
namespace Erdos332.DigitUnion
open Erdos332.Radix
open Erdos332.Orbit hiding circle
set_option autoImplicit false

namespace Octal

def level (s : Bool) : Level Bool where
  b := 8
  E i := if i then {0,2,4,6} else if s then {0,2,3} else {0,1,3}
  two := by decide
  zero i := by cases i <;> cases s <;> decide
  bound i := by cases i <;> cases s <;> decide

set_option maxHeartbeats 1300000 in
theorem table (s i j : Bool) : (level s).omitTop i = true ∧
    ((level s).full i j = true ↔ i ≠ j) ∧
    ((level s).hit i j = true ↔ i=j ∨ s=true) := by
  cases s <;> cases i <;> cases j <;> decide

variable (w : ℕ → Bool)

def pair := build (level ∘ w)

theorem thin (i : Bool) : (pair w).thin i := by
  apply (top_spec _ _).mpr
  exact fun n => ⟨n,le_rfl,(table _ _ i).1⟩

theorem always : From ((pair w).coversAt false true) 0 :=
  fun i _ => (full_spec (level ∘ w) false true i).mpr ((table _ _ _).2.1.mpr (by decide))

theorem ordinary (z : ℤ) :
    ∃ x ∈ (pair w).numbers, ∃ y ∈ (pair w).numbers, (x:ℤ)-y=z := by
  have hh := (pair w).ordinary (thin w) (always w) z
  rw [Family.P,Nat.cast_one,one_mul] at hh
  obtain ⟨x,hx,y,hy,he⟩ := hh
  exact ⟨x,⟨false,hx⟩,y,⟨true,hy⟩,he⟩

theorem live_iff :
    (pair w).live false true ↔ Often (fun n => w n = true) := by
  rw [pair,signal]
  simp only [Function.comp_apply, (table _ _ _).2.2,Bool.false_eq_true,false_or]

theorem dichotomy :
    HasBoundedGaps (D_A (pair w).numbers) ↔ Often (fun n => w n = true) := by
  rw [(pair w).decide_union (thin w)]
  constructor
  · rintro ⟨i,j,hij,r,hr⟩
    have hne := (table (w r) i j).2.1.mp
      ((full_spec (level ∘ w) i j r).mp (hr r le_rfl))
    intro n
    obtain ⟨k,hk,h⟩ := hij n
    exact ⟨k,hk,((table (w k) i j).2.2.mp ((hit_spec (level ∘ w) i j k).mp h)).resolve_left hne⟩
  exact fun h => ⟨false,true,(live_iff w).mpr h,0,always w⟩

theorem all_or_holes :
    (Often (fun n => w n = true) → D_A (pair w).numbers = Set.univ) ∧
    (¬ Often (fun n => w n = true) → ∀ m : ℕ, ∃ r h : ℕ, ∀ e : ℕ, e ≤ m → ∀ z : ℤ,
      (h:ℤ) + e + (pair w).P r*z ∉ D_A (pair w).numbers) := by
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro z
    have hh := (pair w).subgroup (thin w) ((live_iff w).mpr h) (always w) z
    rwa [Family.P,Nat.cast_one,one_mul] at hh
  intro h
  exact (pair w).repeated_holes (thin w) (fun hp =>
    h ((dichotomy w).mp (((pair w).decide_union (thin w)).mpr hp)))

end Octal

end Erdos332.DigitUnion
