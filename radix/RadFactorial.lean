import RadRange

/-! Factorial base, digits from zero up to the rational fraction a/q of the maximum digit. -/
namespace Erdos332.Radix
open Erdos332.Orbit
set_option autoImplicit false

namespace Factorial

variable {a q : ℕ}

def input (h : a ≤ q) (hq : 0 < q) : RangeDigits where
  b i := i+2
  d i := (a*(i+1))/q
  two i := by omega
  bound i := by
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    have := Nat.mul_le_mul_right (i+1) h
    rw [show (i+2)*q=q*(i+1)+q by ring]
    omega

theorem rich_test (h : a ≤ q) (hq : 0 < q) (i : ℕ) :
    (input h hq).b i ≤ 2*(input h hq).d i+1 ↔ ((i+2)/2)*q ≤ a*(i+1) := by
  rw [←Nat.le_div_iff_mul_le hq]
  change i+2 ≤ 2*(a*(i+1)/q)+1 ↔ _
  omega

theorem threshold (h : a ≤ q) (hq : 0 < q) :
    HasBoundedGaps (D_A (input h hq).sys.cantor) ↔ q < 2*a := by
  rw [RangeDigits.criterion]
  constructor
  · rintro ⟨r,hr⟩
    have hv := (rich_test h hq (2*r)).mp (hr _ (by omega))
    rw [show (2*r+2)/2 = r+1 by omega] at hv
    by_contra! hle
    have hh := Nat.mul_le_mul_right (2*r+1) hle
    rw [Nat.mul_assoc] at hh
    have hk : q*(2*r+1)+q=2*((r+1)*q) := by ring
    omega
  intro hi
  refine ⟨q,fun i hl => (rich_test h hq i).mpr ?_⟩
  have hb := Nat.mul_le_mul_right q (show 2*((i+2)/2) ≤ i+2 by omega)
  rw [Nat.mul_assoc,show (i+2)*q=q*(i+1)+q by ring] at hb
  have ha := Nat.mul_le_mul_right (i+1) (show q+1 ≤ 2*a from hi)
  rw [Nat.add_mul,one_mul,Nat.mul_assoc] at ha
  omega

theorem even_place (h : a ≤ q) (hq : 0 < q) (ha : q < 2*a) (r : ℕ) :
    (input h hq).b (2*r) ≤ 2*(input h hq).d (2*r)+1 ↔ q ≤ (2*a-q)*(2*r+1) := by
  rw [rich_test, show (2*r+2)/2=r+1 by omega]
  have he := Nat.sub_add_cancel ha.le
  have hn := congrArg (· * (2*r+1)) he
  rw [Nat.add_mul, Nat.mul_assoc] at hn
  have hk : q*(2*r+1)+q=2*((r+1)*q) := by ring
  omega

theorem last (h : a ≤ q) (hq : 0 < q) (ha : q < 2*a) (r m : ℕ)
    (lo : (2*a-q)*(2*r+1) < q) (hi : q ≤ (2*a-q)*(2*r+3)) :
    width (input h hq).sys.cantor m ↔
      2*(input h hq).sys.size (2*r) ≤ m+2*(input h hq).R (2*r) := by
  apply RangeDigits.last_gap
  · have hh := mt (even_place h hq ha r).mp (not_le_of_gt lo)
    have hl : r ≤ a*(2*r+1)/q := by
      rw [Nat.le_div_iff_mul_le hq]
      have hv := Nat.mul_le_mul_left r ha.le
      rw [show r*(2*a)=a*(2*r) by ring] at hv
      rw [Nat.mul_succ]
      omega
    change ¬(2*r+2 ≤ 2*(a*(2*r+1)/q)+1) at hh
    change 2*r+2=2*(a*(2*r+1)/q)+2
    omega
  intro i hi'
  by_cases he : i%2 = 0
  · have hx : i=2*(i/2) := by omega
    rw [hx,even_place h hq ha]
    exact hi.trans (Nat.mul_le_mul_left _ (by omega))
  rw [rich_test]
  have hv := Nat.mul_le_mul_right (i+1) ha.le
  rw [Nat.mul_assoc,show q*(i+1)=2*(((i+2)/2)*q) by
    rw [←Nat.mul_assoc,show 2*((i+2)/2)=i+1 by omega,Nat.mul_comm]] at hv
  omega

theorem three_fifths (m : ℕ) :
    width (input (a:=3) (q:=5) (by decide) (by decide)).sys.cantor m ↔ 8 ≤ m := by
  rw [last _ _ (by decide) 1 m (by decide) (by decide)]
  change 2*6 ≤ m+2*2 ↔ _
  omega

theorem fifty_nine (m : ℕ) :
    width (input (a:=59) (q:=100) (by decide) (by decide)).sys.cantor m ↔ 128 ≤ m := by
  rw [last _ _ (by decide) 2 m (by decide) (by decide)]
  change 2*120 ≤ m+2*56 ↔ _
  omega

theorem one_half :
    ¬HasBoundedGaps (D_A (input (a:=1) (q:=2) (by decide) (by decide)).sys.cantor) := by
  rw [threshold]
  decide

end Factorial

end Erdos332.Radix
