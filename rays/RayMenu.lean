import RaySquares
import RaySites
import RayStrict

/-! A single fixed table, chosen before seeing the input. -/
noncomputable section
namespace Erdos332.Rays
open Set
open scoped Classical
set_option autoImplicit false

def menu (s : ℕ → ℕ) : Table
  | 0 => base 0
  | q+1 => sites s q

def geometric (n : ℕ) := 2^n

theorem geometric_sep : separated geometric := by
  have grow (n : ℕ) : n+1 ≤ 2^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  intro n
  unfold geometric
  rw [pow_succ]
  have := grow n
  omega

theorem anchored.reindex {A : Set ℕ} {B C : Table} (hp : anchored A B)
    (f : ℕ → ℕ) (e : ∀ i, C (f i) = B i) : anchored A C := by
  intro h hh
  obtain ⟨r,m,u,v,E,F,h₁,h₂,h₃,h₄,h₅,x,y,z⟩ := hp h hh
  refine ⟨f r,m,u,v,E,F,h₁,h₂,h₃,h₄,h₅,?_,?_,z⟩
  · simpa only [present,mark,e] using x
  · simpa only [present,mark,e] using y

theorem menu_square (s : ℕ → ℕ) {α : ℝ} (ha : small α) (ha1 : 1 ≤ α) :
    anchored (squares α) (menu s) :=
  (squares_pass ha ha1).reindex (fun _ => 0) (fun _ => rfl)

theorem menu_island {s : ℕ → ℕ} (hs : separated s) {α : ℝ} (ha : 0 ≤ α)
    (hy : twoBits s (islands s α)) : anchored (islands s α) (menu s) :=
  (islands_pass (starts hs) ((twoBits_iff hs ha).mp hy)).reindex Nat.succ (fun _ => rfl)

end Erdos332.Rays
