import MixMain

/-! The exact width is the supremum of finite circular widths for the live pairs. -/
namespace Erdos332.DigitUnion
open Erdos332.Radix
open Erdos332.Orbit hiding circle
set_option autoImplicit false

namespace Family
variable {ι : Type} (f : Family ι) {i j : ι} {r n h m : ℕ}

def projected (n : ℕ) (d : ℤ) := ∃ i j, f.live i j ∧
  ∃ a ∈ (f.part i).tile n, ∃ b ∈ (f.part j).tile n,
    ∃ c : ℤ, d = (a:ℤ)-b+f.P n*c

def prefixWidth (m n : ℕ) :=
  ∀ t : ℤ, ∃ d : ℤ, f.projected n d ∧ t ≤ d ∧ d < t + (m : ℤ)

theorem project [Fintype ι] (ht : ∀ i, f.thin i) (n : ℕ) {d : ℤ}
    (hd : d ∈ D_A f.numbers) : f.projected n d := by
  obtain ⟨i,j,hi,x,hx,y,hy,he⟩ := (f.decomposition ht _).mp hd
  obtain ⟨a,ha,q,hq⟩ := f.split_at i n hx
  obtain ⟨b,hb,s,hs⟩ := f.split_at j n hy
  refine ⟨i,j,hi,a,ha,b,hb,(q:ℤ)-s,?_⟩
  rw [←he,hq,hs,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,mul_sub]
  omega

theorem unpack {d : ℤ} (hm : ∀ i, f.margin i d.natAbs n)
    (hd : f.projected n d) : d ∈ D_A f.numbers := by
  obtain ⟨i,j,hi,a,ha,b,hb,c,he⟩ := hd
  have ha' := hm i a ha
  have hb' := hm j b hb
  refine f.recurrent_mem (f.persist hi
    ⟨a,(f.part i).tile_in n ha,b,(f.part j).tile_in n hb,?_⟩)
  rcases lt_trichotomy c 0 with h|h|h
  · have hh := mul_le_mul_of_nonneg_left (show c ≤ -1 by omega)
      (show (0 : ℤ) ≤ f.P n by omega)
    rw [mul_neg_one] at hh
    omega
  · rw [h,mul_zero,add_zero] at he
    exact he.symm
  have hh := mul_le_mul_of_nonneg_left (show 1 ≤ c by omega)
    (show (0 : ℤ) ≤ f.P n by omega)
  rw [mul_one] at hh
  omega

theorem exact_width [Fintype ι] (ht : ∀ i, f.thin i) (m : ℕ) :
    width f.numbers m ↔ ∀ n, f.prefixWidth m n := by
  constructor
  · intro h n t
    obtain ⟨d,hd,h1,h2⟩ := h t
    exact ⟨d,f.project ht n hd,h1,h2⟩
  intro h t
  obtain ⟨r,hr⟩ := f.all_margins ht (t.natAbs+m)
  obtain ⟨d,hd,h1,h2⟩ := h r t
  refine ⟨d,f.unpack (fun i a ha => ?_) hd,h1,h2⟩
  have := hr r le_rfl i a ha
  omega

end Family

end Erdos332.DigitUnion
