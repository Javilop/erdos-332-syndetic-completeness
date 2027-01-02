import MeshPacking

/-! If the reach always stalls, repeated translation expands
any sufficiently late dense finite sample by an arbitrary factor. -/
namespace Erdos332.Interlock
set_option autoImplicit false
open Finset
open scoped Classical

variable {A : Set ℕ} {k n : ℕ}

def Dense (A : Set ℕ) (k N H : ℕ) (S : Finset ℕ) : Prop :=
  H ≤ k*S.card ∧ (∀ x ∈ S, x ∈ A ∧ N ≤ x) ∧ (∃ u, ∀ x ∈ S, u ≤ x ∧ x < u+H)

def Multiply (A : Set ℕ) (k n : ℕ) : Prop :=
  ∃ L, ∀ H ≥ L, ∀ S, Dense A k L H S →
    ∃ U : Finset ℕ, n*S.card ≤ 2*U.card ∧
      ∀ p ∈ U, ∃ x ∈ S, ∃ t ≤ L, x+t=p

theorem gain (no : ¬ Test A) (pos : 0 < k) : Multiply A k n := by
  induction n with
  | zero =>
    exact ⟨0,fun _ _ _ _ => ⟨∅,by simp,by simp⟩⟩
  | succ n ih =>
    obtain ⟨L,ih⟩ := ih
    let C := (4*k)*(L+1)
    have pc : 0 < C := Nat.mul_pos (Nat.mul_pos (by decide) pos) (by omega)
    obtain ⟨N,r,st⟩ := stuck no C pc
    refine ⟨L+C+N+r,?_⟩
    rintro H h S ⟨mass,sub,⟨u,box⟩⟩
    have old : Dense A k L H S := by
      exact ⟨mass,fun x hx => ⟨(sub x hx).1,by have := (sub x hx).2;omega⟩,u,box⟩
    obtain ⟨U,sz,wit⟩ := ih H (by omega) S old
    let T := S.filter (fun y => y+r ∈ U)
    have sparse : Sparse T L C := by
      intro y hy a ha lt
      obtain ⟨yS,hit⟩ := mem_filter.mp hy
      have aS := (mem_filter.mp ha).1
      obtain ⟨x,hx,t,ht,eq⟩ := wit _ hit
      have := (sub x hx).2
      have := (sub a aS).2
      exact st.forbid (sub x hx).1 (sub y yS).1 (by omega) eq ht a (sub a aS).1 (by omega) lt
    have lost : 2*T.card ≤ S.card := by
      have bound := sparse.pack (n:=4*k) (u:=u) (H:=H) le_rfl
        (fun x hx => box x (mem_filter.mp hx).1)
      apply Nat.le_of_mul_le_mul_left _ pos
      rw [Nat.mul_assoc] at bound
      rw [Nat.mul_left_comm]
      omega
    let V := (S \ T).image (fun x => x+r)
    have dis : Disjoint U V := by
      rw [disjoint_left]
      intro z hu hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨s,t⟩ := mem_sdiff.mp hx
      exact t (mem_filter.mpr ⟨s,hu⟩)
    have vsize : V.card = S.card - T.card := by
      unfold V
      rw [card_image_of_injective _ (fun x y h => Nat.add_right_cancel h),
        card_sdiff_of_subset (filter_subset _ _)]
    refine ⟨U ∪ V,?_,?_⟩
    · rw [card_union_of_disjoint dis,vsize,Nat.succ_mul]
      omega
    · intro p hp
      rcases mem_union.mp hp with o|v
      · obtain ⟨x,hx,t,ht,eq⟩ := wit p o
        exact ⟨x,hx,t,by omega,eq⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp v
      exact ⟨x,(mem_sdiff.mp hx).1,r,by omega,rfl⟩

end Erdos332.Interlock
