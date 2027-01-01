import RadHole

/-! Between consecutive occupied centers the padded circle supplies every request. -/
namespace Erdos332.Radix
open Erdos332.Orbit
set_option autoImplicit false

variable {p m : ℕ} {S : Set ℕ} {X : Set ℤ}

private theorem enclose (p : ℕ) (hp : 0 < p) (h : thick X) (j : ℤ) :
    ∃ c ∈ X, ∃ l : ℤ, (l = 1 ∨ l = 2) ∧ c+l ∈ X ∧
        (p : ℤ)*c ≤ j ∧ j < (p : ℤ)*c + (p : ℤ)*l := by
  let i := j/(p : ℤ)
  have he : j%(p : ℤ)+p*i = j := Int.emod_add_mul_ediv _ _
  have := Int.emod_nonneg j (show (p : ℤ) ≠ 0 by omega)
  have := Int.emod_lt_of_pos j (show (0 : ℤ) < p by omega)
  by_cases hi : i ∈ X
  · rcases h (i+1) with hx|hx
    · exact ⟨i,hi,1,Or.inl rfl,hx,by omega,by rw [mul_one];omega⟩
    exact ⟨i,hi,2,Or.inr rfl,by rw [show i+2=i+1+1 by omega];exact hx,by omega,
      by rw [mul_two];omega⟩
  have hl := (h (i-1)).resolve_right (by simpa using hi)
  have hr := (h i).resolve_left hi
  exact ⟨i-1,hl,2,Or.inr rfl,by rw [show i-1+2=i+1 by omega]; exact hr,
    by rw [mul_sub,mul_one];omega,by rw [mul_sub,mul_one,mul_two];omega⟩

theorem lap.fill (t : Tile p S) (h : lap (p+p) S m) (ht : thick X) :
    spanOK p S X m := by
  intro j
  obtain ⟨c,hc,l,hl,hcl,hj,hjp⟩ := enclose _ t.pos ht j
  obtain ⟨d,hd,hleft,hright⟩ := h (j-p*c)
  by_cases hover : (p : ℤ)*l ≤ d
  · exact ⟨_,mark.center t hcl,by rw [mul_add]; omega,by rw [mul_add];omega⟩
  have hu : d < (↑(p+p) : ℤ) := by
    rcases hl with rfl|rfl <;> simp only [mul_one,mul_two] at hover <;> omega
  obtain ⟨a,ha,b,hb,x,_,he,h1,h2⟩ := hd.near (t.pad (Nat.le_add_right p p))
  have hx1 : 0 ≤ x := by
    by_contra! h'
    have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ ↑(p+p) by omega)
      (show x+1 ≤ 0 by omega)
    omega
  have hx2 : x ≤ 1 := by
    by_contra! h'
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ x-1 by omega)
      (show (0 : ℤ) ≤ ↑(p+p) by omega)
    rw [mul_one] at hh
    omega
  refine ⟨d+p*c,?_,by omega,by omega⟩
  rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
  · exact ⟨a,ha,b,hb,c,hc,by rw [he]; ring⟩
  have hb' := t.lt hb
  rcases hl with rfl|rfl
  · rw [mul_one] at he hover
    omega
  exact ⟨a,ha,b,hb,c+2,hcl,by rw [he,Nat.cast_add]; ring⟩

end Erdos332.Radix
