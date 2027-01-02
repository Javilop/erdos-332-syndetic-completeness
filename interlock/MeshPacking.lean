import MeshStop
import Mathlib.Data.Finset.Prod

/-! Short intervals with a forbidden annulus occupy only a small
fraction, as witnessed by disjoint translates. -/
namespace Erdos332.Interlock
set_option autoImplicit false
open Finset

def Sparse (E : Finset ℕ) (L C : ℕ) : Prop :=
  ∀ y ∈ E, ∀ x ∈ E, x < y → y ≤ x+L ∨ x+C < y

variable {E : Finset ℕ} {u H L C n : ℕ}

theorem Sparse.pack (h : Sparse E L C) (stop : n*(L+1) ≤ C)
    (box : ∀ x ∈ E, u ≤ x ∧ x < u+H) : n * E.card ≤ H+C := by
  let f : ℕ × ℕ → ℕ := fun p => p.2+p.1*(L+1)
  have no (x y i j : ℕ) (hx : x ∈ E) (hy : y ∈ E) (lt : i < j)
      (jn : j < n) (eq : x+i*(L+1)=y+j*(L+1)) : False := by
    have low := Nat.mul_le_mul_right (L+1) (show i+1 ≤ j from lt)
    rw [Nat.add_mul,one_mul] at low
    have high := Nat.mul_le_mul_right (L+1) jn.le
    have := h x hx y hy (by omega)
    omega
  have inj : Set.InjOn f (↑(range n ×ˢ E) : Set (ℕ × ℕ)) := by
    rintro ⟨i,x⟩ hi ⟨j,y⟩ hj eq
    simp only [mem_coe,mem_product,mem_range] at hi hj
    change x+i*(L+1)=y+j*(L+1) at eq
    rcases lt_trichotomy i j with l|l|l
    · exact (no x y i j hi.2 hj.2 l hj.1 eq).elim
    · subst j
      exact Prod.ext rfl (by dsimp;omega)
    · exact (no y x j i hj.2 hi.2 l hi.1 eq.symm).elim
  have sub : (range n ×ˢ E).image f ⊆ Ico u (u+H+C) := by
    intro x hx
    obtain ⟨⟨i,y⟩,hp,rfl⟩ := mem_image.mp hx
    simp only [mem_product,mem_range] at hp
    have := box y hp.2
    have := Nat.mul_le_mul_right (L+1) hp.1.le
    simp only [mem_Ico,f]
    omega
  have := card_le_card sub
  rw [card_image_of_injOn inj,card_product,card_range,Nat.card_Ico] at this
  omega

end Erdos332.Interlock
