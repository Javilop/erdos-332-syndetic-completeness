import RadCode
import RadLocal

/-! Independent input by ordinary digits and output with FC's intervals of recurring differences. -/
namespace Erdos332.Radix
open Erdos332.Orbit
set_option autoImplicit false

namespace System
variable (s : System)

def byDigits : Set ℕ := {x | ∀ i, (x / s.size i) % s.base i ∈ s.digit i}

theorem digits_spec : s.cantor = s.byDigits := by
  ext x
  constructor
  · intro hx i
    rw [s.tile_factor i,(s.valid_tile i).split,s.tail_join i,(s.valid i).split] at hx
    exact hx.1.2
  intro hx
  have hh (n : ℕ) : x % s.size n ∈ s.tile n := by
    induction n with
    | zero => simp [size,tile,Nat.mod_one]
    | succ n ih =>
      let p := s.size n
      let b := s.base n
      let y := p*(x/p%b)+x%p
      have hy : y ∈ s.tile (n+1) := ⟨_,hx n,_,ih,rfl⟩
      have ht : y < s.size (n+1) := (s.valid_tile _).lt hy
      have he : x = y+s.size (n+1)*(x/p/b) := by
        have h1 := Nat.mod_add_div x p
        have h2 := congrArg (p * ·) (Nat.mod_add_div (x/p) b)
        rw [Nat.mul_add,←Nat.mul_assoc] at h2
        change x = p*(x/p%b)+x%p+p*b*(x/p/b)
        omega
      rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
      exact hy
  have ht := hh x
  rw [Nat.mod_eq_of_lt (s.size_gt x)] at ht
  exact s.tile_in _ ht

theorem digits_classify :
    HasBoundedGaps (D_A s.byDigits) ↔ (Beyond s.C ∧ Often s.J) ∨ Beyond s.U := by
  rw [←s.digits_spec,s.classify]

theorem finite_certificate (a : ℕ → Mask) {r p : ℕ} (hp : 0 < p)
    (he : ∀ i ≥ r, a (i+p) = a i) :
    accepts a r p = true ↔ HasBoundedGaps (D_A (code a).byDigits) := by
  rw [←(code a).digits_spec,accepts_iff a hp he]

theorem arbitrary_set (A : Set ℕ) (h : s.containsTiles A)
    (hd : (Beyond s.C ∧ Often s.J) ∨ Beyond s.U) : HasBoundedGaps (D_A A) := by
  obtain ⟨m,hm,hw⟩ := s.classify.mpr hd
  exact ⟨m,hm,s.contains_transfer h hw⟩

theorem local_classify (A : Set ℕ) (h : s.containsTiles A) (hl : s.localCopies A) :
    HasBoundedGaps (D_A A) ↔ (Beyond s.C ∧ Often s.J) ∨ Beyond s.U := by
  refine ⟨?_,s.arbitrary_set A h⟩
  rintro ⟨m,hm,hw⟩
  exact s.classify.mp ⟨m,hm,s.local_transfer hl hw⟩

end System

end Erdos332.Radix
