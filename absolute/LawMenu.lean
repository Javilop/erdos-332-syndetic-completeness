import LawMemory
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The interval deletion method of the anonymous December 25 paper,
Theorem 4.1. Here cells may reach outside the input. All cells in one
panel have to retain their individual mass, at one common date. -/
namespace Erdos332.Quota.Law
open Finset
open scoped Classical
set_option autoImplicit false

noncomputable def points (A : Set ℕ) (z l : ℕ) :=
  (Ico z (z+l)).filter (· ∈ A)
def nullDensity (A : Set ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N, ∀ l ≥ N, ∀ z, k * (points A z l).card ≤ l

def erased (A : Set ℕ) (c m i : ℕ) : Set ℕ :=
  {x | ∃ y ∈ A, y+c+i*m ≤ x ∧ x < y+c+i*m+m}

variable {A : Set ℕ} {u c m t L K : ℕ}

theorem menu_hits (m : ℕ) (A : Set ℕ) (t c x : ℕ) :
    ((range t).filter fun i => x ∈ erased A c m i).card ≤
    (points A (x+1-(c+t*m)) (t*m)).card := by
  let I := (range t).filter fun i => x ∈ erased A c m i
  have he (i : ℕ) (hi : i ∈ I) : ∃ y ∈ A, y+c+i*m ≤ x ∧ x < y+c+i*m+m :=
    (mem_filter.mp hi).2
  choose! f hf h1 h2 using he
  have hb (i : ℕ) (hi : i ∈ I) : i*m + m ≤ t*m := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right m (mem_range.mp (mem_filter.mp hi).1)
  have hc (i j : ℕ) (hi : i ∈ I) (hj : j ∈ I) (hij : i < j) : f i ≠ f j := by
    have hu := h2 i hi
    have hv := h1 j hj
    have hi' : i*m + m ≤ j*m := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hij
    omega
  apply card_le_card_of_injOn f
  · intro i hi
    have ha := h1 i hi
    have hh := h2 i hi
    have hk := hb i hi
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hf i hi⟩
  intro i hi j hj h
  exact le_antisymm (le_of_not_gt fun h' => hc j i hj hi h' h.symm)
    (le_of_not_gt fun h' => hc i j hi hj h' h)

theorem low_menu (hA : nullDensity A) (hm : 0 < m) (hL : 0 < L)
    (K c : ℕ) : ∃ t, 0 < t ∧ ∀ x : ℕ,
    ((K+1)*L) * ((range t).filter fun i => x ∈ erased A c m i).card ≤ t := by
  obtain ⟨N,hN⟩ := hA ((K+1)*L*m)
    (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hL) hm)
  let t := N+1
  have hl : N ≤ t*m := le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_right _ hm)
  refine ⟨t,Nat.succ_pos _,fun x => ?_⟩
  have h := hN _ hl (x+1-(c+t*m))
  apply le_trans (Nat.mul_le_mul_left _ (menu_hits m A t c x))
  apply Nat.le_of_mul_le_mul_right _ hm
  rwa [Nat.mul_right_comm]

theorem menu_load {E : ℕ → Set ℕ}
    (h : ∀ x : ℕ, ((K+1)*L) * ((range t).filter fun i => x ∈ E i).card ≤ t)
    (s : Cell) :
    ((K+1)*L) * (∑ i ∈ range t, count (tape (E i)) s) ≤ t*s.length := by
  induction s with
  | nil => simp [count]
  | cons x s ih =>
    have hx : ∑ i ∈ range t, bit (tape (E i)) x =
        ((range t).filter fun i => x ∈ E i).card := by
      rw [card_eq_sum_ones,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hh : x ∈ E i <;> simp [bit,tape,hh]
    simp only [count,List.length_cons,sum_add_distrib,hx,Nat.mul_add,Nat.mul_one]
    rw [Nat.add_comm (t * s.length)]
    exact Nat.add_le_add (h x) ih

noncomputable def failCell (E : ℕ → Set ℕ) (t L : ℕ) (s : Cell) :=
  (range t).filter fun i => s.length < L * count (tape (E i)) s

theorem bad_count {E : ℕ → Set ℕ}
    (h : ∀ x : ℕ, ((K+1)*L) * ((range t).filter fun i => x ∈ E i).card ≤ t)
    (s : Cell) : (K+1)*(failCell E t L s).card ≤ t := by
  by_cases hs : 0 < s.length
  · have hh : (failCell E t L s).card * s.length ≤
        L * ∑ i ∈ range t, count (tape (E i)) s := by
      calc
        _ = ∑ _i ∈ failCell E t L s, s.length := by simp
        _ ≤ ∑ i ∈ failCell E t L s, L * count (tape (E i)) s :=
          sum_le_sum (fun _ hi => (mem_filter.mp hi).2.le)
        _ ≤ ∑ i ∈ range t, L * count (tape (E i)) s :=
          sum_le_sum_of_subset (filter_subset _ _)
        _ = _ := (mul_sum ..).symm
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left (K+1) hh).trans (by rw [← Nat.mul_assoc]; exact menu_load h s)
  have hnil := List.length_eq_zero_iff.mp (by omega : s.length = 0)
  simp [hnil,failCell,count]

end Erdos332.Quota.Law
