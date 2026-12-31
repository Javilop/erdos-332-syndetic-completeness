import EraseBand
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A deterministic cut and an independent colour class by double counting. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

def colorable (U : Set ℕ) (X : Finset ℕ) (k : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ x ∈ X, f x < k) ∧
    ∀ x ∈ X, ∀ y ∈ X, x < y → y-x ∈ U → f x ≠ f y

def independent (U : Set ℕ) (X : Finset ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x < y → y-x ∉ U

theorem swap_counts (p : ℕ → ℕ → Prop) [∀ i x, Decidable (p i x)] (S X : Finset ℕ) :
    ∑ i ∈ S, (X.filter (p i)).card = ∑ x ∈ X, (S.filter (fun i => p i x)).card := by
  simp only [card_filter]
  exact sum_comm

theorem cheap_cut (b : Band) (X : Finset ℕ) :
    ∃ t < b.P, b.P * (X.filter (b.cut t)).card ≤ X.card := by
  have hc (x : ℕ) : ((range b.P).filter (fun i => b.cut i x)).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨hit,hix⟩ := mem_filter.mp hi
    obtain ⟨hjt,hjx⟩ := mem_filter.mp hj
    exact le_antisymm (le_of_not_gt fun h => b.one_cut h (mem_range.mp hit) hjx hix)
      (le_of_not_gt fun h => b.one_cut h (mem_range.mp hjt) hix hjx)
  obtain ⟨t,ht,hm⟩ := exists_min_image (range b.P) (fun i => (X.filter (b.cut i)).card)
    ⟨0,mem_range.mpr b.hp⟩
  refine ⟨t,mem_range.mp ht,?_⟩
  calc
    _ = ∑ _i ∈ range b.P, (X.filter (b.cut t)).card := by simp
    _ ≤ ∑ i ∈ range b.P, (X.filter (b.cut i)).card := sum_le_sum hm
    _ = _ := swap_counts b.cut _ _
    _ ≤ ∑ _x ∈ X, 1 := sum_le_sum (fun x _ => hc x)
    _ = _ := (card_eq_sum_ones X).symm

theorem heavy_class {U : Set ℕ} {X : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (h : colorable U X k) :
    ∃ Y ⊆ X, independent U Y ∧ X.card ≤ k * Y.card := by
  obtain ⟨f,hf,he⟩ := h
  let p := fun i x : ℕ => f x = i
  obtain ⟨t,ht,hm⟩ := exists_max_image (range k) (fun i => (X.filter (p i)).card)
    ⟨0,mem_range.mpr hk⟩
  refine ⟨X.filter (p t),filter_subset _ _,?_,?_⟩
  · intro x hx y hy hxy hU
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    obtain ⟨h3,h4⟩ := mem_filter.mp hy
    exact he x h1 y h3 hxy hU (Eq.trans h2 (Eq.symm h4))
  calc
    _ = ∑ _x ∈ X, 1 := card_eq_sum_ones X
    _ ≤ ∑ x ∈ X, ((range k).filter (fun i => p i x)).card := by
      exact sum_le_sum (fun x hx => card_pos.mpr
        ⟨f x,mem_filter.mpr ⟨mem_range.mpr (hf x hx),rfl⟩⟩)
    _ = ∑ i ∈ range k, (X.filter (p i)).card := (swap_counts p (range k) X).symm
    _ ≤ ∑ _i ∈ range k, (X.filter (p t)).card := sum_le_sum hm
    _ = _ := by simp

end Erdos332.Quota.Erase
