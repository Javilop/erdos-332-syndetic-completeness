import RadStep

/-! The two periodic predicates reduce to bounded tests on a single digit alphabet. -/
namespace Erdos332.Radix
open Erdos332.Orbit
set_option autoImplicit false

variable {b : ℕ} {E : Set ℕ} {x : ℤ}

theorem residues.shift (h : x ∈ residues b E) (k : ℤ) :
    x + b*k ∈ residues b E := by
  obtain ⟨a,ha,c,hc,y,_,he⟩ := h
  exact ⟨a,ha,c,hc,y+k,trivial,by rw [he]; ring⟩

theorem residues.neg (h : x ∈ residues b E) : -x ∈ residues b E := by
  obtain ⟨a,ha,c,hc,y,_,he⟩ := h
  exact ⟨c,hc,a,ha,-y,trivial,by rw [he];ring⟩

private theorem residue_at (e : Tile b E) {i : ℕ} (hi : i < b) :
    (i : ℤ) ∈ residues b E ↔ ∃ a ∈ E, ∃ c ∈ E, a=i+c ∨ b+a=i+c := by
  constructor
  · intro hm
    obtain ⟨a,ha,c,hc,y,_,he,h1,h2⟩ := mark.near e hm
    have hl : 0 ≤ y := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ b by omega) (show y+1 ≤ 0 by omega)
      omega
    have hr : y ≤ 1 := by
      by_contra! h
      have hh := mul_le_mul_of_nonneg_left (show 1 ≤ y-1 by omega) (show (0 : ℤ) ≤ b by omega)
      rw [mul_one] at hh
      omega
    refine ⟨a,ha,c,hc,?_⟩
    rcases (show y=0 ∨ y=1 by omega) with rfl|rfl <;> simp only [mul_zero,mul_one] at he <;> omega
  rintro ⟨a,ha,c,hc,h|h⟩
  · exact ⟨a,ha,c,hc,0,trivial,by rw [mul_zero];omega⟩
  exact ⟨a,ha,c,hc,1,trivial,by rw [mul_one];omega⟩

theorem cyclic_iff (e : Tile b E) :
    cyclic b E ↔ ∀ i < b, ∃ a ∈ E, ∃ c ∈ E, a=i+c ∨ b+a=i+c := by
  refine ⟨fun h i hi => (residue_at e hi).mp (h i),?_⟩
  intro h z
  have hb := e.pos
  have := Int.emod_nonneg z (show (b : ℤ) ≠ 0 by omega)
  have := Int.emod_lt_of_pos z (show (0 : ℤ) < b by omega)
  have hi : (z%b).toNat < b := by omega
  have hm := (residue_at e hi).mpr (h _ hi)
  rw [Int.toNat_of_nonneg (by omega)] at hm
  simpa only [Int.emod_add_mul_ediv] using residues.shift hm (z/b)

private theorem half_digit (e : Tile b E) {i : ℕ} (hi : i ≤ b) :
    (i : ℤ) ∈ residues (b+b) E ↔ ∃ a ∈ E, ∃ c ∈ E, a=i+c := by
  have := e.pos
  rw [residue_at (e.pad (Nat.le_add_right b b)) (by omega)]
  constructor
  · rintro ⟨a,ha,c,hc,h⟩
    have := e.lt hc
    exact ⟨a,ha,c,hc,by omega⟩
  rintro ⟨a,ha,c,hc,h⟩
  exact ⟨a,ha,c,hc,Or.inl h⟩

theorem paired_iff (e : Tile b E) :
    paired b E ↔ ∀ i < b, ∃ a ∈ E, ∃ c ∈ E, a=i+c ∨ a=i+1+c := by
  constructor
  · intro h i hi
    have q := h (i : ℤ)
    rw [←Nat.cast_one (R:=ℤ),←Nat.cast_add,half_digit e hi.le,half_digit e hi] at q
    rcases q with ⟨a,ha,c,hc,h⟩|⟨a,ha,c,hc,h⟩
    · exact ⟨a,ha,c,hc,Or.inl h⟩
    exact ⟨a,ha,c,hc,Or.inr h⟩
  intro h
  let B : ℤ := ↑(b+b)
  have hh (j : ℤ) (hj : 0 ≤ j) (hk : j < b) :
      j ∈ residues (b+b) E ∨ j+1 ∈ residues (b+b) E := by
    have hl : j.toNat < b := by omega
    obtain ⟨a,ha,c,hc,he⟩ := h _ hl
    have hx : (j.toNat : ℤ) = j := by omega
    rcases he with he|he
    · left
      rw [←hx]
      exact (half_digit e hl.le).mpr ⟨a,ha,c,hc,he⟩
    right
    rw [show j+1=((j.toNat+1 : ℕ) : ℤ) by omega]
    exact (half_digit e hl).mpr ⟨a,ha,c,hc,he⟩
  intro i
  have hb := e.pos
  have hB : B=(b:ℤ)+b := by simp [B]
  have hi := Int.emod_nonneg i (show B ≠ 0 by omega)
  have hi' := Int.emod_lt_of_pos i (show 0 < B by omega)
  have he := Int.emod_add_mul_ediv i B
  by_cases hk : i%B < (b : ℤ)
  · rcases hh _ hi hk with hx|hx
    · left
      convert residues.shift hx (i/B) using 1
      exact he.symm
    right
    rw [show i+1=(i%B+1)+B*(i/B) by omega]
    exact residues.shift hx _
  rcases hh (B-i%B-1) (by omega) (by omega) with hx|hx
  · right
    rw [show i+1= -(B-i%B-1)+B*(i/B+1) by rw [mul_add,mul_one];omega]
    exact residues.shift (residues.neg hx) _
  left
  rw [show i= -(B-i%B-1+1)+B*(i/B+1) by rw [mul_add,mul_one];omega]
  exact residues.shift (residues.neg hx) _

theorem paired.nonzero (e : Tile b E) (hb : 2 ≤ b) (h : paired b E) : ∃ i ∈ E, 0 < i := by
  obtain ⟨a,ha,c,_,he⟩ := (paired_iff e).mp h 1 hb
  exact ⟨a,ha,by omega⟩

end Erdos332.Radix
