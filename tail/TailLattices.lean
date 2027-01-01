import TailTopology

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! A separation theorem stronger than hardness of the full
problem. Positive inputs here have arbitrarily long arithmetic
progressions with a *fixed* step. Negative inputs have vanishing
local occupancy at every fixed separation. -/

open Finset
open scoped Classical
variable {x : MatrixBits} {i j a b : ℕ}

def lattice (i a : ℕ) :=
  ∃ p ≤ i, a = anchor i + ((Nat.unpair i).1+1)*p

def family (x : MatrixBits) :=
  {a : ℕ | ∃ i, lattice i a ∧ x (Nat.unpair i) = true}

theorem band (h : lattice i a) :
    anchor i ≤ a ∧ a ≤ anchor i + (i+2)^2 := by
  obtain ⟨p,hp,rfl⟩ := h
  have hm : (Nat.unpair i).1 ≤ i := by
    have := Nat.left_le_pair (Nat.unpair i).1 (Nat.unpair i).2
    simpa using this
  have ht := Nat.mul_le_mul (show (Nat.unpair i).1+1 ≤ i+2 by omega) (show p ≤ i+2 by omega)
  rw [← pow_two] at ht
  omega

theorem band_gap (h : i < j) (ha : lattice i a) (hb : lattice j b) : a+i < b := by
  have := across i
  have := (band ha).2
  have := (band hb).1
  have : anchor (i+1) ≤ anchor j := anchors.monotone h
  omega

theorem unique_band (h : lattice i a) (g : lattice j a) : i = j := by
  rcases lt_trichotomy i j with ht|ht|ht
  · have := band_gap ht h g;omega
  · exact ht
  have := band_gap ht g h;omega

theorem continuous_family : Continuous (fun x => tape (family x)) := by
  apply continuous_pi
  intro a
  by_cases h : ∃ i, lattice i a
  · obtain ⟨i,hi⟩ := h
    have e : (fun x => tape (family x) a) = fun x : MatrixBits => x (Nat.unpair i) := by
      funext y
      apply Bool.eq_iff_iff.mpr
      rw [tape_reads]
      constructor
      · rintro ⟨j,hj,hx⟩
        rwa [unique_band hi hj]
      exact fun ha => ⟨i,hi,ha⟩
    exact e.symm ▸ continuous_apply _
  have e : (fun x => tape (family x) a) = fun _ : MatrixBits => false := by
    funext y
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,tape_reads]
    exact fun ⟨i,h1,_⟩ => h ⟨i,h1⟩
  rw [e]
  exact continuous_const

def runs (A : Set ℕ) := ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, ∃ u, ∀ j ≤ n, u+d*j ∈ A

theorem fixed_step (h : x ∈ S₃) : runs (family x) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m+1,Nat.succ_pos _,fun n => ?_⟩
  obtain ⟨i,hi,he⟩ := hm n
  let k := Nat.pair m i
  have hk : Nat.unpair k = (m,i) := Nat.unpair_pair m i
  refine ⟨anchor k,fun j hj => ⟨k,⟨j,hj.trans (hi.trans (Nat.right_le_pair ..)),?_⟩,?_⟩⟩
  · rw [hk]
  rw [hk]
  exact he

theorem runs_positive {A : Set ℕ} (h : runs A) : positive A := by
  obtain ⟨d,hd,hh⟩ := h
  refine ⟨d,fun n => ?_⟩
  by_cases hn : n = 0
  · exact ⟨0,by omega⟩
  obtain ⟨u,hu⟩ := hh n
  let t := (n-1)/d+1
  let f (z : ℕ) := u+d*z
  have hi : Function.Injective f := by
    intro p q hp
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hp)
  have he : (range t).image f ⊆ ((Ico u (u+n)).filter (· ∈ A)) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    have hh : p ≤ (n-1)/d := Nat.le_of_lt_succ (mem_range.mp hp)
    have hl := (Nat.mul_le_mul_left d hh).trans (Nat.mul_div_le (n-1) d)
    have hp' : p ≤ d*p := Nat.le_mul_of_pos_left _ hd
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right _ _,by unfold f;omega⟩,hu p (by omega)⟩
  have hc := card_le_card he
  rw [card_image_of_injective _ hi,card_range] at hc
  refine ⟨u,le_trans ?_ (Nat.mul_le_mul_left d hc)⟩
  have := Nat.div_add_mod (n-1) d
  have := Nat.mod_lt (n-1) hd
  unfold t
  rw [Nat.mul_add,Nat.mul_one]
  omega

end Erdos332.Quota.Law.Fixed.Inspection.Tail
