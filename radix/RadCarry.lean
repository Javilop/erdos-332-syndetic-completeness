import RadCantor

/-! A carry cannot create neighbors if every digit alphabet above the cut lacks them. -/
namespace Erdos332.Radix
open Erdos332.Orbit
set_option autoImplicit false

namespace System
variable (s : System)

private theorem no_successor {n i x : ℕ} (h : ∀ j ≥ i, ¬s.J j)
    (hx : x ∈ s.tail i) (hy : x+1 ∈ s.finiteWord i n) : False := by
  induction n generalizing i x with
  | zero =>
    have : x+1 = 0 := hy
    omega
  | succ n ih =>
    rw [s.tail_join i] at hx
    rw [finiteWord] at hy
    obtain ⟨u,hu,a,ha,he⟩ := hx
    obtain ⟨v,hv,b,hb,hf⟩ := hy
    have ha' := (s.valid i).lt ha
    have hb' := (s.valid i).lt hb
    have h₁ : u ≤ v := by
      by_contra! h'
      have hh := Nat.mul_le_mul_left (s.base i) (show v+1 ≤ u from h')
      rw [Nat.mul_succ] at hh
      omega
    have h₂ : v ≤ u+1 := by
      by_contra! h'
      have hh := Nat.mul_le_mul_left (s.base i) (show u+2 ≤ v from h')
      rw [Nat.mul_add,Nat.mul_two] at hh
      omega
    rcases (show v=u ∨ v=u+1 by omega) with rfl|rfl
    · exact h i le_rfl ⟨a,ha,by rw [show a+1=b by omega];exact hb⟩
    exact ih (fun j hj => h j (by omega)) hu hv

theorem isolated {i : ℕ} (h : ∀ j ≥ i, ¬s.J j) : ¬touch (s.tail i) := by
  rintro ⟨x,hx,n,hy⟩
  exact s.no_successor h hx hy

end System

end Erdos332.Radix
