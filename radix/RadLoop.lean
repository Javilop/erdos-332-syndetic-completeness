import RadStep

/-! From integral residue witnesses to the rows of an ORBIT circle. -/
namespace Erdos332.Radix
open Erdos332.Orbit
set_option autoImplicit false

variable {p m : ℕ} {S : Set ℕ}

noncomputable def circle (p : ℕ) (S : Set ℕ) : Tape :=
  bit {n | n%p ∈ S}

@[simp] theorem circle_true {j : ℕ} : circle p S j = true ↔ j%p ∈ S := bit_true

theorem circle_repeat (p : ℕ) (S : Set ℕ) : repeats (circle p S) p := by
  intro i
  apply Bool.eq_iff_iff.mpr
  simp

theorem mark.window (t : Tile p S) {d : ℤ} (h : mark p S Set.univ d)
    (hd : 0 ≤ d) : ∃ i < p, circle p S i = true ∧ circle p S (i+d.toNat) = true := by
  obtain ⟨a,ha,b,hb,x,_,he⟩ := h
  have hx : 0 ≤ x := by
    by_contra! h'
    have hh := mul_le_mul_of_nonneg_left (show x ≤ -1 by omega)
      (show (0 : ℤ) ≤ p by omega)
    rw [mul_neg_one] at hh
    have := t.lt ha
    omega
  have he' : b+d.toNat = a+p*x.toNat := by
    zify
    rw [Int.toNat_of_nonneg hd,Int.toNat_of_nonneg hx]
    omega
  refine ⟨b,t.lt hb,circle_true.mpr (by rwa [Nat.mod_eq_of_lt (t.lt hb)]),circle_true.mpr ?_⟩
  rw [he',Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (t.lt ha)]
  exact ha

theorem lap.rows (t : Tile p S) (h : lap p S m) : covers (circle p S) p m := by
  intro j _
  obtain ⟨d,hd,h1,h2⟩ := h j
  exact ⟨d.toNat,by omega,by omega,hd.window t (by omega)⟩

theorem lap.realize {A : Set ℕ} {h : ℕ} (t : Tile p S) (l : lap p S m)
    (g : legal (bit A) (circle p S) h) : test (bit A) h m :=
  remove_cap.mpr ⟨p,t.pos,circle p S,circle_repeat _ _,g,l.rows t⟩

theorem Tile.split (t : Tile p S) {E : Set ℕ} {v : ℕ} :
    v ∈ join p S E ↔ v/p ∈ E ∧ v%p ∈ S := by
  constructor
  · rintro ⟨e,he,a,ha,rfl⟩
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ t.pos,Nat.div_eq_of_lt (t.lt ha),
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (t.lt ha),zero_add]
    exact ⟨he,ha⟩
  rintro ⟨hx,hy⟩
  exact ⟨_,hx,_,hy,(Nat.div_add_mod _ _).symm⟩

end Erdos332.Radix
