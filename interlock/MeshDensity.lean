import MeshMass

/-! A strict extension of positive upper Banach density. -/
namespace Erdos332.Interlock
set_option autoImplicit false
open Finset
open scoped Classical

/-- Some fixed reciprocal density on arbitrarily long integer intervals.
The finite sample may omit any of the marks. -/
def Positive (A : Set ℕ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∀ N : ℕ, ∃ H ≥ N, ∃ S, Dense A q 0 H S

variable {A : Set ℕ}

theorem Positive.late (p : Positive A) :
    ∃ k : ℕ, 0 < k ∧ ∀ L : ℕ, ∃ H > L, ∃ S, Dense A k L H S := by
  obtain ⟨q,hq,p⟩ := p
  refine ⟨2*q,by omega,fun L => ?_⟩
  obtain ⟨H,hl,S,h,sub,w,box⟩ := p (L+1+2*(q*L))
  let T := S \ range L
  have ts : T ⊆ S := sdiff_subset
  have count : S.card ≤ T.card + L := by
    have le : S ⊆ T ∪ range L := by
      intro x hx
      by_cases k : x ∈ range L
      · exact mem_union.mpr (Or.inr k)
      exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hx,k⟩))
    have z := (card_le_card le).trans (card_union_le T (range L))
    rwa [card_range] at z
  refine ⟨H,by omega,T,?_,?_,w,fun x hx => box x (ts hx)⟩
  · have e := Nat.mul_le_mul_left q count
    rw [Nat.mul_add] at e
    rw [Nat.mul_assoc]
    omega
  · intro x hx
    have ex := (mem_sdiff.mp hx).2
    rw [mem_range] at ex
    exact ⟨(sub x (ts hx)).1,by omega⟩

theorem Positive.test (p : Positive A) : Test A := by
  by_contra denial
  obtain ⟨k,pk,dense⟩ := p.late
  obtain ⟨L,boost⟩ := gain (n:=4*k) denial pk
  obtain ⟨H,hl,S,hs⟩ := dense L
  obtain ⟨U,sz,wit⟩ := boost H hl.le S hs
  obtain ⟨mass,_,u,box⟩ := hs
  have sub : U ⊆ Ico u (u+H+L) := by
    intro x hx
    obtain ⟨y,hy,t,ht,rfl⟩ := wit x hx
    have := box y hy
    rw [mem_Ico]
    omega
  have := card_le_card sub
  rw [Nat.card_Ico] at this
  rw [Nat.mul_assoc] at sz
  omega

end Erdos332.Interlock
