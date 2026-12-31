import EraseLower
import Mathlib.Logic.Equiv.Finset

/-! A local sparseness condition stable under well-separated unions. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

def localBound (s : ℕ) (X : Finset ℕ) : Prop :=
  ∀ r : ℕ, 0 < r → r ≤ s → ∀ z, ∀ Y ⊆ X, (∀ x ∈ Y, z ≤ x ∧ x < z+r*r) → Y.card ≤ r

def apart (s : ℕ) (X Y : Finset ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, x + s*s < y

def spaced (k : ℕ) (X : Finset ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x < y → k ≤ y-x

def press (k : ℕ) (F X : Finset ℕ) : Prop :=
  ∀ Y ⊆ X, independent (↑F) Y → k*Y.card ≤ X.card

def cofinal (A : Set ℕ) := ∀ u : ℕ, ∃ x ∈ A, u ≤ x

variable {s k r z : ℕ} {X Y F : Finset ℕ}

theorem distinct_bins {x y : ℕ} (hr : 0 < r) (hz : z ≤ x) (h : r ≤ y-x) :
    (x-z)/r < (y-z)/r := by
  apply Nat.le_div_iff_mul_le hr |>.mpr
  rw [Nat.succ_mul,Nat.mul_comm ((x-z)/r)]
  have := Nat.mul_div_le (x-z) r
  omega

theorem packed (hx : spaced X.card X) (s : ℕ) : localBound s X := by
  intro r hr _ z Y hy hz
  by_cases hk : X.card ≤ r
  · exact le_trans (card_le_card hy) hk
  let f (x : ℕ) := (x-z)/r
  have hm : Set.MapsTo f Y (range r) := by
    intro x h
    obtain ⟨hl,hu⟩ := hz x h
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hr).mpr (by omega))
  have hs {x y : ℕ} (h1 : x ∈ Y) (h2 : y ∈ Y) (hxy : x < y) : f x < f y :=
    distinct_bins hr (hz x h1).1 (le_trans (le_of_not_ge hk) (hx x (hy h1) y (hy h2) hxy))
  have hi : Set.InjOn f Y := by
    intro x h1 y h2 he
    rcases lt_trichotomy x y with h|h|h
    · exact False.elim ((hs h1 h2 h).ne he)
    · exact h
    exact False.elim ((hs h2 h1 h).ne he.symm)
  exact (card_le_card_of_injOn f hm hi).trans (card_range _).le

theorem apart_disjoint (h : apart s X Y) : Disjoint X Y := by
  apply disjoint_left.mpr
  intro x hx hy
  have := h x hx x hy
  omega

theorem local_union (hx : localBound s X) (hy : localBound s Y) (h : apart s X Y) :
    localBound s (X ∪ Y) := by
  intro r hr hs z Z hz hh
  by_cases hc : Z ⊆ X
  · exact hx _ hr hs _ Z hc hh
  obtain ⟨y,hyz,hny⟩ := not_subset.mp hc
  have hyy := (mem_union.mp (hz hyz)).resolve_left hny
  apply hy _ hr hs z Z _ hh
  intro x hxz
  apply (mem_union.mp (hz hxz)).resolve_left
  intro hxx
  have := h x hxx y hyy
  have := (hh x hxz).1
  have := (hh y hyz).2
  have := Nat.mul_le_mul hs hs
  omega

theorem press_clique (hx : clique (↑F) s X) (he : X.card = k) : press k F X := by
  intro Y hy hi
  have hc : Y.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x h1 y h2
    rcases lt_trichotomy x y with h|h|h
    · exact False.elim (hi x h1 y h2 h (hx x (hy h1) y (hy h2) h).2)
    · exact h
    exact False.elim (hi y h2 x h1 h (hx y (hy h2) x (hy h1) h).2)
  simpa only [he,Nat.mul_one] using Nat.mul_le_mul_left k hc

theorem press_union (hx : press k F X) (hy : press k F Y) (h : Disjoint X Y) :
    press k F (X ∪ Y) := by
  intro Z hz hi
  have hc {S : Finset ℕ} : independent (↑F) (Z ∩ S) :=
    fun x ha y hb => hi x (mem_inter.mp ha).1 y (mem_inter.mp hb).1
  have hu : Z ⊆ (Z ∩ X) ∪ (Z ∩ Y) := by
    intro z hh
    rcases mem_union.mp (hz hh) with g|g
    · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hh,g⟩))
    exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨hh,g⟩))
  have hl := Nat.mul_le_mul_left k (le_trans (card_le_card hu) (card_union_le _ _))
  rw [card_union_of_disjoint h]
  rw [Nat.mul_add] at hl
  exact le_trans hl (Nat.add_le_add (hx _ inter_subset_right hc) (hy _ inter_subset_right hc))

def admissible (X : Finset ℕ) := spaced X.card X ∨ X.card ≤ 2

theorem admissible_local (ha : admissible X) (s : ℕ) : localBound s X := by
  rcases ha with h|h
  · exact packed h s
  intro r hr _ z Y hy hh
  have hc := card_le_card hy
  by_cases he : r = 1
  · subst r
    refine card_le_one.mpr ?_
    intro x h1 y h2
    have := hh x h1
    have := hh y h2
    omega
  omega

end Erdos332.Quota.Erase
