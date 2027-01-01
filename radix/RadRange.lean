import RadInterval
import RadUniform

/-! All interval masks reduce to a single tail test. The last deficient digit sets the width. -/
namespace Erdos332.Radix
open Erdos332.Orbit
set_option autoImplicit false

structure RangeDigits where
  b : ℕ → ℕ
  d : ℕ → ℕ
  two : ∀ i, 2 ≤ b i
  bound : ∀ i, d i < b i

namespace RangeDigits
variable (a : RangeDigits)

def sys : System := ⟨a.b,fun i => segment (a.d i),a.two,fun i => Segment.valid (a.bound i)⟩

def R : ℕ → ℕ
  | 0 => 0
  | n+1 => a.sys.size n*a.d n+R n

theorem topR (n : ℕ) : Top (a.sys.tile n) (a.R n) := by
  induction n with
  | zero =>
    exact ⟨rfl,fun {i} (h : i=0) => Nat.le_of_eq h⟩
  | succ n ih => exact ih.update (Segment.top (a.d n))

theorem double_formula (n m : ℕ) :
    a.sys.G n m ↔ 2*a.sys.size n ≤ m+2*a.R n := by
  induction n with
  | zero => rw [a.sys.first_G];simp [R,System.size]
  | succ n ih =>
    let p := a.sys.size n
    let d := a.d n
    let b := a.b n
    have hdb : d < b := a.bound n
    have hnb : 2*d < b+b := by omega
    let h := b+b-2*d
    have he : p*h+p*(2*d)=p*(b+b) := by rw [←Nat.mul_add,Nat.sub_add_cancel hnb.le]
    rw [show p*(2*d)=2*(p*d) by ring, show p*(b+b)=2*(p*b) by ring] at he
    have hl := Nat.mul_le_mul_left p (show 2 ≤ h by unfold h;omega)
    rw [Nat.mul_two] at hl
    have ht := exact_double (m:=m) (b:=b) (a.sys.valid_tile n) (a.topR n)
        (Segment.long_gap hnb) (show 2 ≤ h by unfold h;omega)
    change a.sys.G (n+1) m ↔ a.sys.G n m ∧ p*h ≤ m+2*a.R n at ht
    rw [ht,ih]
    change (2*p ≤ m+2*a.R n ∧ p*h ≤ m+2*a.R n) ↔ 2*(p*b) ≤ m+2*(p*d+a.R n)
    omega

theorem rich (i : ℕ) : a.sys.C i ↔ a.b i ≤ 2*a.d i+1 := Segment.cyclic_test (a.bound i)

theorem touches {r : ℕ} (h : From a.sys.C r) : Often a.sys.J := by
  intro n
  let i := max n r
  have hh := (a.rich i).mp (h i (le_max_right n r))
  have := a.two i
  exact ⟨i,le_max_left n r,(Segment.touch_test _).mpr (by omega)⟩

theorem criterion : HasBoundedGaps (D_A a.sys.cantor) ↔
    ∃ r, ∀ i ≥ r, a.b i ≤ 2*a.d i+1 := by
  rw [a.sys.classify]
  constructor
  · rintro (⟨⟨r,h⟩,_⟩|⟨r,h⟩)
    · exact ⟨r,fun i hi => (a.rich i).mp (h i hi)⟩
    exact ⟨r,fun i hi => by
      have hh := (Segment.paired_test (a.bound i)).mp (h i hi)
      omega⟩
  rintro ⟨r,h⟩
  have hh : From a.sys.C r := fun i hi => (a.rich i).mpr (h i hi)
  exact Or.inl ⟨⟨r,hh⟩,a.touches hh⟩

theorem last_gap (n m : ℕ) (h0 : a.b n = 2*a.d n+2)
    (ht : ∀ i > n, a.b i ≤ 2*a.d i+1) :
    width a.sys.cantor m ↔ 2*a.sys.size n ≤ m+2*a.R n := by
  have hc : From a.sys.C (n+1) := fun i hi => (a.rich i).mpr (ht i hi)
  have hn : ¬a.sys.C n := fun h => by have := (a.rich n).mp h;omega
  rw [a.sys.one_lap hc (a.touches hc),←a.double_formula]
  constructor
  · exact fun h => catch_pad (a.sys.valid_tile n) (b:=a.b n) (E:=segment (a.d n)) hn h
  intro h
  exact step_lap.mpr (lap.fill (a.sys.valid_tile n) h (Segment.small_gap (a.bound n) h0.le))

end RangeDigits

end Erdos332.Radix
