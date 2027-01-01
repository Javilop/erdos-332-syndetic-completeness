import BarLengthBound

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! Examples with a finite initial segment followed by a lattice.
For each shortfall r, the width cannot be decreased by even one. -/

open scoped Classical

def extreme (r : ℕ) :=
  {x | x < needed (r-1) ∨ (0 < x ∧ allowance r ∣ x)}

variable {r t R i x y : ℕ}

theorem short_success {N : ℕ} (ht : t < r) (hn : needed t ≤ N) :
    stripe (extreme r) N t 1 := by
  apply fit_inside hn
  exact fun _ hx => Or.inl (lt_of_lt_of_le hx (grew.monotone (by omega)))

theorem wide_apart (hx : x ∈ extreme r) (hy : y ∈ extreme r)
    (h : x < y) (hs : y < x + allowance r) : x < needed (r-1) := by
  refine Or.resolve_right hx ?_
  rintro ⟨hp,hd⟩
  have hn := Nat.le_of_dvd (by omega : 0 < y-x)
    (Nat.dvd_sub ((Or.resolve_left hy (by
      have := Nat.le_of_dvd hp hd
      have := allot r
      by_cases hr : 0 < r
      · have := margin hr
        omega
      have he : r = 0 := by omega
      rw [he]; change ¬ y < 0; omega)).2) hd)
  omega

theorem over {N : ℕ} (hr : 0 < r) : ¬stripe (extreme r) N r 1 := by
  rintro ⟨x,hx,he⟩
  obtain ⟨i,hi,hu,hy⟩ := he (r-1) (by omega)
  have heq : i = r-1 := by omega
  rw [heq, Nat.sub_add_cancel hr] at hy
  have hx' := (hx.1 (r-1) (by omega)).2.2
  have := margin hr
  have := wide_apart hx' hy (by omega) (by omega)
  have hmin := minimum_span hr hx
  have := grew (show r-1 < r by omega)
  rcases hy with h|⟨hp,hd⟩
  · omega
  have := Nat.le_of_dvd hp hd
  omega

theorem fail_small (hR : allowance r ≤ R) {m : ℕ} (hm : m < allowance r)
    (hr : 0 < r) : ¬stripe (extreme r) (horizon R) R m := by
  rintro ⟨x,hx,he⟩
  obtain ⟨i,_,hi,hy⟩ := he 0 (by omega)
  obtain ⟨hh,_,ha⟩ := hx.1 i (by omega)
  have := wide_apart ha hy (by omega) (by omega)
  have := margin hr
  omega

theorem obstruction_extreme (hr : 0 < r) (hR : r ≤ R) :
    obstruction (extreme r) R = r := by
  refine le_antisymm (Nat.find_min' (miss_exists (extreme r) R) (show firstMiss (extreme r) R r from ⟨hr,Or.inr (over hr)⟩)) ?_
  have hx : firstMiss (extreme r) R (obstruction (extreme r) R) := Nat.find_spec _
  by_contra! h
  have := grew (show obstruction (extreme r) R < R by omega)
  have := roomy R
  exact (hx.2.resolve_left (by omega)) (short_success h (by omega))

theorem tight (hr : 0 < r) {m : ℕ} (hm : m < allowance r) :
    ¬ exactWidth (extreme r) m := by
  intro hw
  obtain ⟨d,hd,hl,hu⟩ := hw 1
  obtain ⟨x,y,hx,hy,hX,hY,hd⟩ := (mem_iff ..).mp hd (allowance r)
  have := wide_apart hy hx (by omega) (by omega)
  have := margin hr
  omega
end Erdos332.Quota.Law.Fixed.Inspection
