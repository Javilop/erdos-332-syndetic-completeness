import MixMargin

/-! A failed digit after a sufficiently long blank suffix forbids an interval modulo the next place value. -/
namespace Erdos332.DigitUnion
open Erdos332.Radix
open Erdos332.Orbit hiding circle
set_option autoImplicit false

namespace Family
variable {ι : Type} (f : Family ι) {i j : ι} {r n h m : ℕ}

def diff (i j : ι) (d : ℤ) :=
  ∃ x ∈ (f.part i).cantor, ∃ y ∈ (f.part j).cantor, (x : ℤ)-y=d

theorem digits (i : ι) (n : ℕ) {x : ℕ} (hx : x ∈ (f.part i).cantor) :
    ∃ a ∈ (f.part i).tile n, ∃ e ∈ f.digit i n, ∃ u : ℤ,
      (x : ℤ) = a + (f.P n : ℤ) * ((e : ℤ) + (f.base n : ℤ)*u) := by
  obtain ⟨z,hz,t,rfl⟩ := f.split_at i (n+1) hx
  rw [f.grow_tile] at hz
  obtain ⟨e,he,a,ha,rfl⟩ := hz
  exact ⟨a,ha,e,he,t,by rw [P];push_cast;ring⟩

theorem miss (marg : f.margin j m n) (bad : ¬ f.coversAt i j n) :
    ∃ d : ℤ, ∀ e : ℕ, e ≤ m → ∀ q : ℤ,
      ¬ f.diff i j ((f.P n : ℤ)*d + e + (f.P (n+1) : ℤ)*q) := by
  obtain ⟨d,hd⟩ := not_forall.mp bad
  refine ⟨d,?_⟩
  rintro e he q ⟨x,hx,y,hy,eq⟩
  obtain ⟨a,ha,u,hu,s,hs⟩ := f.digits i n hx
  obtain ⟨b,hb,v,hv,t,ht⟩ := f.digits j n hy
  have ha' := (f.tile i n).lt ha
  have hb' := marg b hb
  let c : ℤ := u-v+(f.base n : ℤ)*(s-t-q)-d
  have key : (e : ℤ) = a-b + (f.P n : ℤ)*c := by
    rw [hs,ht,P] at eq
    push_cast at eq
    unfold c
    calc
      (e : ℤ) = ((f.P n:ℤ)*d+e+(f.P n:ℤ)*f.base n*q) -
          (f.P n:ℤ)*d-(f.P n:ℤ)*f.base n*q := by ring
      _ = _ := by rw [←eq];ring
  rcases lt_trichotomy c 0 with h|h|h
  · have hh := mul_le_mul_of_nonneg_left (show c ≤ -1 by omega)
      (show (0 : ℤ) ≤ f.P n by omega)
    rw [mul_neg_one] at hh
    omega
  · exact hd ⟨u,hu,v,hv,s-t-q,by unfold c at h;omega⟩
  have hh := mul_le_mul_of_nonneg_left (show 1 ≤ c by omega)
    (show (0 : ℤ) ≤ f.P n by omega)
  rw [mul_one] at hh
  omega

end Family

end Erdos332.DigitUnion
