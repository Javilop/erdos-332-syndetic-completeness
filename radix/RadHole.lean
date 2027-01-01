import RadSpan

/-! A missing center forces the padded circle. Two consecutive holes force a long gap. -/
namespace Erdos332.Radix
open Erdos332.Orbit
set_option autoImplicit false

variable {p m : ℕ} {S : Set ℕ} {X : Set ℤ}

private theorem nat_mul_mono (p : ℕ) {x y : ℤ} (h : x ≤ y) :
    (p : ℤ)*x ≤ (p : ℤ)*y := mul_le_mul_of_nonneg_left h (by omega)

theorem spanOK.hole (t : Tile p S) (h : spanOK p S X m) {z : ℤ} (hz : z ∉ X) :
    lap (p+p) S m := by
  let c := z-1
  have hc : c+1 ∉ X := by simpa [c] using hz
  have ht := t.pos
  apply lap.first (by omega)
  intro j hj hjp
  obtain ⟨d,hd,hl,hr⟩ := h (p*c+j)
  by_cases htop : (p : ℤ)*c+(p+p : ℕ) ≤ d
  · exact ⟨_,mark.zero (t.pad (Nat.le_add_right p p)) 1,by rw [mul_one]; omega,
      by rw [mul_one]; omega⟩
  obtain ⟨a,ha,b,hb,x,hx,he,h1,h2⟩ := hd.near t
  have hx1 : c ≤ x := by
    by_contra! h'
    have := nat_mul_mono p (show x+1 ≤ c by omega)
    omega
  have hx2 : x ≤ c+2 := by
    by_contra! h'
    have hm := nat_mul_mono p (show c+2 ≤ x-1 by omega)
    rw [mul_add,mul_two] at hm
    omega
  have hmid : x ≠ c+1 := by rintro rfl; contradiction
  refine ⟨d-p*c,?_,by omega,by omega⟩
  rcases (show x=c ∨ x=c+2 by omega) with rfl|rfl
  · exact ⟨a,ha,b,hb,0,trivial,by rw [he]; ring⟩
  exact ⟨a,ha,b,hb,1,trivial,by rw [he,Nat.cast_add]; ring⟩

theorem spanOK.pair (t : Tile p S) (h : spanOK p S X m) (hm : m ≤ p+1) :
    thick X := by
  intro i
  obtain ⟨d,hd,hl,hr⟩ := h (p*i)
  obtain ⟨_,_,_,_,x,hx,_,h1,h2⟩ := hd.near t
  have hx1 : i ≤ x := by
    by_contra! h'
    have := nat_mul_mono p (show x+1 ≤ i by omega)
    omega
  have hx2 : x ≤ i+1 := by
    by_contra! h'
    have hh := nat_mul_mono p (show i+1 ≤ x-1 by omega)
    rw [mul_add,mul_one] at hh
    omega
  rcases (show x=i ∨ x=i+1 by omega) with rfl|rfl
  · exact Or.inl hx
  exact Or.inr hx

end Erdos332.Radix
