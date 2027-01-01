import MixFamily

/-! Cyclic coverage of cross-differences lifts through a succession of digits. -/
namespace Erdos332.DigitUnion
open Erdos332.Radix
open Erdos332.Orbit hiding circle
set_option autoImplicit false

namespace Family
variable {ι : Type} (f : Family ι) {i j : ι} {r n h m : ℕ}

def liftAt (i j : ι) (r n : ℕ) :=
  ∀ z : ℤ, ∃ a ∈ (f.part i).tile n, ∃ b ∈ (f.part j).tile n, ∃ c : ℤ,
    (f.P r : ℤ)*z = (a : ℤ)-b+f.P n*c

theorem lift_prefix (hc : From (f.coversAt i j) r) (hn : r ≤ n) : f.liftAt i j r n := by
  induction hn with
  | refl => exact fun z => ⟨0,(f.tile i _).start,0,(f.tile j _).start,z,by simp⟩
  | @step l hl ih =>
    intro z
    obtain ⟨a,ha,b,hb,c,he⟩ := ih z
    obtain ⟨x,hx,y,hy,d,hd⟩ := hc l hl c
    rw [f.grow_tile,f.grow_tile]
    exact ⟨_,⟨x,hx,a,ha,rfl⟩,_,⟨y,hy,b,hb,rfl⟩,d,by rw [he,hd,P];push_cast;ring⟩

theorem lap_of_lift {S : Set ℕ} (hl : f.liftAt i j r n)
    (hi : (f.part i).tile n ⊆ S) (hj : (f.part j).tile n ⊆ S) :
    lap (f.P n) S (f.P r) := by
  intro z
  let p : ℤ := f.P r
  have hp : 0 < p := by unfold p; exact_mod_cast f.pos r
  have hu := Int.emod_lt_of_pos (-z) hp
  have hv := Int.emod_nonneg (-z) (ne_of_gt hp)
  have he := Int.emod_add_mul_ediv (-z) p
  obtain ⟨a,ha,b,hb,c,hd⟩ := hl (-((-z)/p))
  refine ⟨p*(-((-z)/p)),⟨a,hi ha,b,hj hb,c,trivial,hd⟩,?_,?_⟩
  · rw [mul_neg];omega
  · change _ < z+p
    rw [mul_neg];omega

theorem residue_test (i j : ι) (n : ℕ) :
    f.coversAt i j n ↔ ∀ d < f.base n, ∃ a ∈ f.digit i n, ∃ b ∈ f.digit j n,
      a=d+b ∨ f.base n+a=d+b := by
  constructor
  · intro h d hd
    obtain ⟨a,ha,b,hb,c,hc⟩ := h d
    have := (f.valid i n).lt ha
    have := (f.valid j n).lt hb
    have h1 : 0 ≤ c := by
      by_contra! h'
      have q := mul_le_mul_of_nonneg_left (show c ≤ -1 by omega)
        (show (0 : ℤ) ≤ f.base n by omega)
      rw [mul_neg_one] at q
      omega
    have h2 : c ≤ 1 := by
      by_contra! h'
      have q := mul_le_mul_of_nonneg_left (show 2 ≤ c by omega)
        (show (0 : ℤ) ≤ f.base n by omega)
      rw [mul_two] at q
      omega
    refine ⟨a,ha,b,hb,?_⟩
    rcases (show c=0 ∨ c=1 by omega) with rfl|rfl <;> simp only [mul_zero,mul_one] at hc <;> omega
  intro h z
  let p : ℤ := f.base n
  have hp : 0 < p := by unfold p; have := f.two n;omega
  have hu := Int.emod_lt_of_pos z hp
  have hv := Int.emod_nonneg z (ne_of_gt hp)
  have he := Int.emod_add_mul_ediv z p
  obtain ⟨a,ha,b,hb,hd⟩ := h (z%p).toNat (by unfold p at *;omega)
  rcases hd with hd|hd
  · exact ⟨a,ha,b,hb,z/p,by change z = _ + p*_; omega⟩
  exact ⟨a,ha,b,hb,z/p+1,by change z = _ + p*_;rw [mul_add,mul_one];unfold p at *;omega⟩

end Family

end Erdos332.DigitUnion
