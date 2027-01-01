import MixFamily

/-! Omitting the final digit gives arbitrarily long blank intervals before every tile. -/
namespace Erdos332.DigitUnion
open Erdos332.Radix
open Erdos332.Orbit hiding circle
set_option autoImplicit false

namespace Family
variable {ι : Type} (f : Family ι) {i j : ι} {r n h m : ℕ}

def margin (i : ι) (m n : ℕ) :=
  ∀ x ∈ (f.part i).tile n, x+m < f.P n

theorem margin_start (hn : f.base n-1 ∉ f.digit i n) (hm : m < f.P n) :
    f.margin i m (n+1) := by
  intro x hx
  rw [f.grow_tile] at hx
  obtain ⟨e,he,a,ha,rfl⟩ := hx
  have := (f.valid i n).lt he
  have hd : e ≠ f.base n-1 := fun eq => hn (eq ▸ he)
  have := (f.tile i n).lt ha
  have hh := Nat.mul_le_mul_left (f.P n) (show e+2 ≤ f.base n by omega)
  rw [Nat.mul_add,Nat.mul_two] at hh
  rw [P]
  omega

theorem margin_mono (h : f.margin i m r) (le : r ≤ n) : f.margin i m n := by
  induction le with
  | refl => exact h
  | @step l _ ih =>
    intro x hx
    rw [f.grow_tile] at hx
    obtain ⟨e,he,a,ha,rfl⟩ := hx
    have := ih a ha
    have hh := Nat.mul_le_mul_left (f.P l) ((f.valid i l).lt he)
    rw [Nat.mul_succ] at hh
    rw [P]
    omega

theorem margins (hi : f.thin i) (m : ℕ) : Beyond (f.margin i m) := by
  obtain ⟨n,hn,ha⟩ := hi m
  have := f.growth n
  exact ⟨n+1,fun _ h => f.margin_mono (f.margin_start ha (by omega)) h⟩

theorem all_margins [Fintype ι] (ht : ∀ i, f.thin i) (m : ℕ) :
    ∃ r, ∀ n ≥ r, ∀ i, f.margin i m n := by
  choose r hr using fun i => f.margins (ht i) m
  exact ⟨Finset.univ.sup r,fun n hn i =>
    hr i n (le_trans (Finset.le_sup (f:=r) (Finset.mem_univ _)) hn)⟩

theorem blank (hm : ∀ i, f.margin i m n) {a q : ℕ} (ha : a < f.P n)
    (last : f.P n ≤ a+m) : f.P n*q+a ∉ f.numbers := by
  rintro ⟨i,hi⟩
  rw [f.split i n, (f.tile i n).cell ha] at hi
  exact (not_lt_of_ge last) (hm i a hi.2)

end Family

end Erdos332.DigitUnion
