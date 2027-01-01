import RadDigits
import RadGap

/-! Initial segments of the digit alphabet. The central empty interval gives the exact doubled cost. -/
namespace Erdos332.Radix
open Erdos332.Orbit
set_option autoImplicit false

def segment (d : ℕ) : Set ℕ := {i | i ≤ d}

namespace Segment
variable {b d : ℕ}

theorem valid (hd : d < b) : Tile b (segment d) :=
  ⟨Nat.zero_le _,fun hi => lt_of_le_of_lt hi hd⟩

theorem top (d : ℕ) : Top (segment d) d := ⟨Nat.le_refl d,fun h => h⟩

theorem cyclic_test (hd : d < b) : cyclic b (segment d) ↔ b ≤ 2*d+1 := by
  rw [cyclic_iff (valid hd)]
  simp only [segment,Set.mem_ofPred_eq]
  constructor
  · intro h
    by_contra! hbad
    obtain ⟨a,ha,c,hc,he⟩ := h (d+1) (by omega)
    omega
  intro h i hi
  by_cases hh : i ≤ d
  · exact ⟨i,hh,0,by omega,Or.inl rfl⟩
  exact ⟨0,by omega,b-i,by omega,Or.inr (by omega)⟩

theorem paired_test (hd : d < b) : paired b (segment d) ↔ b = d+1 := by
  rw [paired_iff (valid hd)]
  simp only [segment,Set.mem_ofPred_eq]
  constructor
  · intro h
    obtain ⟨a,ha,c,hc,he⟩ := h (b-1) (by omega)
    omega
  exact fun hb i hi => ⟨i,by omega,0,by omega,Or.inl rfl⟩

theorem touch_test (d : ℕ) : touch (segment d) ↔ 0 < d := by
  constructor
  · rintro ⟨i,_,hi⟩
    exact Nat.le_trans (Nat.succ_pos i) hi
  exact fun hd => ⟨0,Nat.zero_le _,hd⟩

theorem inside {j : ℤ} (hj : -(d:ℤ) ≤ j) (hk : j ≤ d) :
    j ∈ residues b (segment d) := by
  exact ⟨j.toNat,show j.toNat ≤ d by omega,(-j).toNat,show (-j).toNat ≤ d by omega,
    0,trivial,by rw [mul_zero];omega⟩

theorem sided {j : ℤ} (k : ℤ) (hj : -(d:ℤ) ≤ j-b*k) (hk : j-b*k ≤ d) :
    j ∈ residues b (segment d) := by
  have hh := residues.shift (b:=b) (inside hj hk) k
  rwa [sub_add_cancel] at hh

theorem small_gap (hd : d < b) (hb : b ≤ 2*d+2) :
    thick (residues b (segment d)) := by
  intro j
  have := Int.emod_nonneg j (show (b:ℤ) ≠ 0 by omega)
  have := Int.emod_lt_of_pos j (show (0:ℤ)<b by omega)
  have := Int.emod_add_mul_ediv j (b:ℤ)
  by_cases h : j%b ≤ d
  · exact Or.inl (sided (j/b) (by omega) (by omega))
  right
  apply sided (j/b+1) <;> rw [mul_add,mul_one] <;> omega

theorem long_gap (hd : 2*d < b) : Peak (residues b (segment d)) (b-2*d) := by
  constructor
  · intro j
    have := Int.emod_nonneg j (show (b:ℤ) ≠ 0 by omega)
    have := Int.emod_lt_of_pos j (show (0:ℤ)<b by omega)
    have := Int.emod_add_mul_ediv j (b:ℤ)
    let k := j/(b:ℤ)
    by_cases h : j%b < d
    · exact ⟨j,sided k (by unfold k;omega) (by unfold k;omega),j+1,
        sided k (by unfold k;omega) (by unfold k;omega),le_rfl,by omega,by omega⟩
    by_cases h' : (b:ℤ)-d ≤ j%b
    · have he : (b:ℤ)*(k+1) = b*k+b := by rw [mul_add,mul_one]
      exact ⟨j,sided (k+1) (by unfold k at *;omega) (by unfold k at *;omega),j+1,
        sided (k+1) (by unfold k at *;omega) (by unfold k at *;omega),le_rfl,by omega,by omega⟩
    refine ⟨(b:ℤ)*k+d,sided k (by omega) (by omega),b*k+b-(d:ℤ),
      sided (k+1) ?_ ?_,?_,?_,?_⟩
    all_goals simp only [k,mul_add,mul_one]; omega
  refine ⟨d,?_⟩
  rintro x ⟨a,ha,c,hc,y,_,he⟩
  change a ≤ d at ha
  change c ≤ d at hc
  by_cases h : y ≤ 0
  · have := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ b by omega) h
    omega
  have hh := mul_le_mul_of_nonneg_left (show 1 ≤ y by omega) (show (0:ℤ) ≤ b by omega)
  rw [mul_one] at hh
  omega

end Segment

end Erdos332.Radix
