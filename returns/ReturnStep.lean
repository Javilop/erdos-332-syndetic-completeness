import MeshLimits

/-! A pair on the left and a single observation on the right.
The positive direction goes through the original two-list rule. -/
namespace Erdos332.Returns
open Set Interlock
set_option autoImplicit false

theorem singleton_pair (u v h : ℕ) : Mesh {v} {u,u+h} h := by
  rintro a b c d ⟨ha,hb,_⟩ ⟨hc,hd,le⟩ (⟨x,hx,w⟩|⟨x,hx,w⟩) <;>
    simp only [Set.mem_singleton_iff, Set.mem_insert_iff] at *
  · omega
  · right
    refine ⟨x,hx,?_⟩
    omega

theorem advance {A : Set ℕ} {u v h N r : ℕ} (a : u ∈ A) (b : u + h ∈ A) (c : v ∈ A)
    (late : N ≤ u) (lo : u + r < v) (hi : v ≤ u + r + h) :
    Step A h N r (r+1) := by
  refine ⟨{v},{u,u+h},finite_singleton _,(finite_singleton _).insert _,?_,?_,?_,?_,
    singleton_pair u v h,⟨v,rfl,u+h,by simp,by omega⟩,⟨v,rfl,u,by simp,by omega⟩⟩
  · simpa using c
  · exact Set.insert_subset a (Set.singleton_subset_iff.mpr b)
  · simpa using (show N ≤ v by omega)
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    intro x g
    omega

end Erdos332.Returns
