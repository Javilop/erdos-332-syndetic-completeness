import MixHoles
import MixPositive
import MixSplit

/-! Sharp dichotomy for finite unions, including a structural sufficient condition for arbitrary supersets. -/
namespace Erdos332.DigitUnion
open Erdos332.Radix
open Erdos332.Orbit hiding circle
set_option autoImplicit false

namespace Family
variable {ι : Type} (f : Family ι) {i j : ι} {r n h m : ℕ}

theorem repeated_holes [Fintype ι] (ht : ∀ i, f.thin i) (bad : ¬ f.passes) (m : ℕ) :
    ∃ r h : ℕ, ∀ e : ℕ, e ≤ m → ∀ q : ℤ,
      (h : ℤ)+e+f.P r*q ∉ D_A f.numbers := by
  obtain ⟨r,h,hz⟩ := f.blocked ht bad Finset.univ m
  refine ⟨r,h,fun e he q hd => ?_⟩
  obtain ⟨i,j,hi,hj⟩ := (f.decomposition ht _).mp hd
  exact hz (i,j) (Finset.mem_univ _) hi e he q hj

theorem decide_union [Fintype ι] (ht : ∀ i, f.thin i) :
    HasBoundedGaps (D_A f.numbers) ↔ f.passes := by
  constructor
  · rintro ⟨m,_,hw⟩
    by_contra hb
    obtain ⟨r,h,hh⟩ := f.repeated_holes ht hb m
    obtain ⟨d,hd,h1,h2⟩ := hw h
    apply hh (d-h).toNat (by omega) 0
    rw [mul_zero,add_zero,Int.toNat_of_nonneg (by omega),show (h:ℤ)+(d-h)=d by omega]
    exact hd
  rintro ⟨i,j,hl,r,hc⟩
  exact ⟨_,f.pos _,f.positive ht hl hc⟩

theorem ordinary (ht : ∀ i, f.thin i) (hc : From (f.coversAt i j) r) (z : ℤ) :
    f.diff i j ((f.P r : ℤ)*z) := by
  let d := (f.P r : ℤ)*z
  obtain ⟨l,hl⟩ := f.margins (ht i) d.natAbs
  obtain ⟨k,hk⟩ := f.margins (ht j) d.natAbs
  let n := r+l+k
  obtain ⟨a,ha,b,hb,c,he⟩ := f.lift_prefix hc (show r ≤ n by unfold n;omega) z
  change d = _ at he
  have ha' := hl n (by unfold n;omega) a ha
  have hb' := hk n (by unfold n;omega) b hb
  refine ⟨a,(f.part i).tile_in n ha,b,(f.part j).tile_in n hb,?_⟩
  change _ = d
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

theorem subgroup (ht : ∀ i, f.thin i) (hl : f.live i j)
    (hc : From (f.coversAt i j) r) (z : ℤ) :
    (f.P r : ℤ)*z ∈ D_A f.numbers :=
  f.recurrent_mem (f.persist hl (f.ordinary ht hc z))

theorem sufficient [Fintype ι] (ht : ∀ i, f.thin i) (hp : f.passes)
    {A : Set ℕ} (hA : f.numbers ⊆ A) : HasBoundedGaps (D_A A) := by
  obtain ⟨m,hm,hw⟩ := (f.decide_union ht).mpr hp
  refine ⟨m,hm,fun z => ?_⟩
  obtain ⟨d,hd,h1,h2⟩ := hw z
  refine ⟨d,(mem_iff _ _).mpr ?_,h1,h2⟩
  intro N
  obtain ⟨x,y,hx,hy,hX,hY,he⟩ := (mem_iff _ _).mp hd N
  exact ⟨_,_,hA hx,hA hy,hX,hY,he⟩

end Family

end Erdos332.DigitUnion
