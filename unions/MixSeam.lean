import MixMargin

/-! A marked word with blank left context and blank suffix closes in the ordinary block graph. -/
namespace Erdos332.DigitUnion
open Erdos332.Radix
open Erdos332.Orbit hiding circle
set_option autoImplicit false

namespace Family
variable {ι : Type} (f : Family ι) {i j : ι} {r n h m : ℕ}

def cell (n q : ℕ) := {a : ℕ | a < f.P n ∧ f.P n*q+a ∈ f.numbers}

theorem cell_sub (q n : ℕ) (hq : q ∈ f.digit i n) :
    (f.part i).tile n ⊆ f.cell n q := by
  intro a ha
  refine ⟨(f.tile i n).lt ha,i,?_⟩
  rw [f.split i n]
  exact ⟨q,(f.part i).digit_mem hq,a,ha,rfl⟩

theorem seam {q : ℕ} (hq : 0 < q) (hl : h < f.P n)
    (hm : ∀ i, f.margin i h n) :
    legal (bit f.numbers) (circle (f.P n) (f.cell n q)) h := by
  let p := f.P n
  intro j
  let t := j%p
  have ht : t < p := Nat.mod_lt _ (f.pos n)
  by_cases hb : t+h < p
  · refine ⟨p*q+t,funext fun k => Bool.eq_iff_iff.mpr ?_⟩
    change circle p (f.cell n q) (j+k.val) = true ↔ bit f.numbers (p*q+t+k.val) = true
    rw [circle_true, bit_true, ←Nat.mod_add_mod]
    have hk : t+k.val < p := by omega
    rw [Nat.mod_eq_of_lt hk, Nat.add_assoc]
    exact and_iff_right hk
  let a := q-1
  have hpq : p*q = p*a+p := by rw [←Nat.mul_succ];congr 1;omega
  refine ⟨p*a+t,funext fun k => Bool.eq_iff_iff.mpr ?_⟩
  change circle p (f.cell n q) (j+k.val) = true ↔ bit f.numbers (p*a+t+k.val) = true
  rw [circle_true,bit_true,←Nat.mod_add_mod,Nat.add_assoc]
  by_cases hk : t+k.val < p
  · rw [Nat.mod_eq_of_lt hk]
    exact iff_of_false (fun hw => f.blank hm hk (by change p ≤ _;omega) hw.2)
      (f.blank hm hk (by change p ≤ _;omega))
  let v := t+k.val-p
  have hv : v < p := by change h < p at hl; unfold v;omega
  have he : t+k.val=p+v := by unfold v;omega
  change (t+k.val)%p ∈ f.cell n q ↔ p*a+(t+k.val) ∈ f.numbers
  rw [he,Nat.add_mod_left,Nat.mod_eq_of_lt hv,←Nat.add_assoc,←hpq]
  exact and_iff_right hv

end Family

end Erdos332.DigitUnion
