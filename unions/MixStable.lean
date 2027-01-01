import MixMoving
import MixEqual

/-! Transfer through bounded displacements, and an exact test on perturbed octal examples. -/
namespace Erdos332.DigitUnion
open Erdos332.Radix
open Erdos332.Orbit hiding circle
set_option autoImplicit false

def near (A B : Set ℕ) (R : ℕ) :=
  ∀ x ∈ A, ∃ y ∈ B, x ≤ y+R ∧ y ≤ x+R

theorem transfer_width {A B : Set ℕ} {R m : ℕ} (h : near A B R) (hw : width A m) :
    width B (m+4*R) := by
  apply unsigned
  intro t
  apply pigeon
  intro N
  obtain ⟨d,hd,hd1,hd2⟩ := hw (↑t+2*↑R)
  obtain ⟨x,y,hx,hy,_,hn,he⟩ := (mem_iff _ _).mp hd (N+R)
  obtain ⟨a,ha,ha1,ha2⟩ := h x hx
  obtain ⟨b,hb,hb1,hb2⟩ := h y hy
  exact ⟨a-b,by omega,by omega,b,by omega,hb,by rwa [show b+(a-b)=a by omega]⟩

theorem stable {A B : Set ℕ} {R : ℕ} (h : near A B R) (k : near B A R) :
    HasBoundedGaps (D_A A) ↔ HasBoundedGaps (D_A B) := by
  constructor
  · rintro ⟨m,hm,hw⟩
    exact ⟨m+4*R,by omega,transfer_width h hw⟩
  rintro ⟨m,hm,hw⟩
  exact ⟨m+4*R,by omega,transfer_width k hw⟩

namespace Octal
variable (w : ℕ → Bool)

theorem grids : moving (pair w).numbers 1 0 ↔ Often (fun n => w n=true) := by
  constructor
  · exact fun h => (dichotomy w).mp (moving_sufficient h)
  intro h H
  obtain ⟨l,hl⟩ := (pair w).margins (thin w true) H
  obtain ⟨n,hn,hh⟩ := (live_iff w).mpr h l
  refine ⟨pair w,0,n,0,Nat.zero_le _,le_refl 1,fun t ht _ => always w t ht,
    hl n hn,hh,?_⟩
  intro i x hx
  exact ⟨x,⟨i,((pair w).part i).tile_in _ hx⟩,by omega,by omega⟩

theorem perturbed {A : Set ℕ} {R : ℕ} (h : near A (pair w).numbers R)
    (k : near (pair w).numbers A R) :
    HasBoundedGaps (D_A A) ↔ Often (fun n => w n = true) :=
  (stable h k).trans (dichotomy w)

end Octal

end Erdos332.DigitUnion
