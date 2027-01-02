import RayIslands
import RaySquares
import OrbScale

/-! Same finite row predicate and period cap as ORBIT. -/
namespace Erdos332.Rays
open Set Orbit
set_option autoImplicit false

theorem rows_two {A : Set ℕ} {B : Table} (hp : passes A B) :
    ∀ h, test (bit A) h 2 := by
  apply (sharp A 2).mpr
  intro z
  obtain ⟨d,hd,hl,hr⟩ := two hp z
  exact ⟨d,hd,hl,by omega⟩

theorem rows_one {A : Set ℕ} {B : Table} (hp : anchored A B) :
    ∀ h, test (bit A) h 1 := by
  apply (sharp A 1).mpr
  intro z
  have hz : z ∈ D_A A := by rw [Rays.all hp]; exact mem_univ _
  exact ⟨z,hz,le_rfl,by omega⟩

theorem island_rows {s : ℕ → ℕ} (hs : ∀ n : ℕ, n ≤ s n) {α : ℝ} (ha : small α) :
    ∀ h, test (bit (Rays.islands s α)) h 1 := rows_one (islands_pass hs ha)

theorem square_rows {α : ℝ} (ha : small α) (ha1 : 1 ≤ α) :
    ∀ h, test (bit (squares α)) h 1 := rows_one (squares_pass ha ha1)

end Erdos332.Rays
