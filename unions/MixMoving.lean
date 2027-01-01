import MixWidth

/-! Finite grids may change entirely from scale to scale. Every mark may move independently. -/
namespace Erdos332.DigitUnion
open Erdos332.Radix
open Erdos332.Orbit hiding circle
set_option autoImplicit false

namespace Family
variable {ι : Type} (f : Family ι) {i j : ι} {r n h m : ℕ}

theorem short_lift (hn : r ≤ n) (hc : ∀ t, r ≤ t → t < n → f.coversAt i j t) :
    f.liftAt i j r n := by
  induction hn with
  | refl => exact fun z => ⟨0,(f.tile i _).start,0,(f.tile j _).start,z,by simp⟩
  | @step l hl ih =>
    intro z
    obtain ⟨a,ha,b,hb,c,he⟩ := ih (fun t ht hn => hc t ht (by omega)) z
    obtain ⟨x,hx,y,hy,d,hd⟩ := hc l hl (by omega) c
    rw [f.grow_tile,f.grow_tile]
    exact ⟨_,⟨x,hx,a,ha,rfl⟩,_,⟨y,hy,b,hb,rfl⟩,d,by rw [he,hd,P];push_cast;ring⟩

theorem positive_grid (hl : f.liftAt i j r n) (hm : f.margin j h n)
    (t : ℕ) (hb : t+f.P r ≤ h) :
    ∃ a ∈ (f.part i).tile n, ∃ b ∈ (f.part j).tile n, t+b ≤ a ∧ a < t+b+f.P r := by
  let p : ℤ := f.P r
  have hp : 0 < p := by unfold p; exact_mod_cast f.pos r
  have hu := Int.emod_lt_of_pos (-(t:ℤ)) hp
  have hv := Int.emod_nonneg (-(t:ℤ)) (ne_of_gt hp)
  have he := Int.emod_add_mul_ediv (-(t:ℤ)) p
  obtain ⟨a,ha,b,hb',c,hd⟩ := hl (-((-(t:ℤ))/p))
  change p * _ = _ at hd
  rw [mul_neg] at hd
  have ha' := (f.tile i n).lt ha
  have hb'' := hm b hb'
  refine ⟨a,ha,b,hb',?_⟩
  unfold p at *
  rcases lt_trichotomy c 0 with h|h|h
  · have hh := mul_le_mul_of_nonneg_left (show c ≤ -1 by omega)
      (show (0 : ℤ) ≤ f.P n by omega)
    rw [mul_neg_one] at hh
    omega
  · rw [h,mul_zero,add_zero] at hd
    omega
  have hh := mul_le_mul_of_nonneg_left (show 1 ≤ c by omega)
    (show (0 : ℤ) ≤ f.P n by omega)
  rw [mul_one] at hh
  omega

end Family

def copy (A : Set ℕ) (u R : ℕ) (S : Set ℕ) :=
  ∀ x ∈ S, ∃ a ∈ A, u+x ≤ a ∧ a ≤ u+x+R

def moving (A : Set ℕ) (B R : ℕ) :=
  ∀ H : ℕ, ∃ (f : Family Bool) (r n u : ℕ), r ≤ n ∧ f.P r ≤ B ∧
    (∀ t, r ≤ t → t < n → f.coversAt false true t) ∧ f.margin true H n ∧
    f.common false true n ∧
    (∀ i, copy A u R ((f.part i).tile (n+1)))

theorem moving_width {A : Set ℕ} {B R : ℕ} (h : moving A B R) : width A (B+2*R) := by
  apply unsigned
  intro t
  apply pigeon
  intro N
  obtain ⟨f,r,n,u,hr,hB,hc,hm,⟨q,hq,h1,h2⟩,ha⟩ := h (N+t+R+B)
  obtain ⟨x,hx,y,hy,hl,hh⟩ := f.positive_grid (f.short_lift hr hc) hm (t+R) (by omega)
  have hs := hm y hy
  have hq' := Nat.le_mul_of_pos_right (f.P n) hq
  have ht := ha false
  have hv := ha true
  rw [f.grow_tile] at ht hv
  obtain ⟨a,hA,hax,hxa⟩ := ht _ ⟨q,h1,x,hx,rfl⟩
  obtain ⟨b,hb,hby,hyb⟩ := hv _ ⟨q,h2,y,hy,rfl⟩
  exact ⟨a-b,by omega,by omega,b,by omega,hb,by rwa [show b+(a-b)=a by omega]⟩

theorem moving_sufficient {A : Set ℕ} {B R : ℕ} (h : moving A B R) :
    HasBoundedGaps (D_A A) := by
  obtain ⟨f,r,_,_,_,hp,_⟩ := h 0
  have := f.pos r
  exact ⟨B+2*R,by omega,moving_width h⟩

end Erdos332.DigitUnion
