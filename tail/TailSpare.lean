import TailPack

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! The endpoint improvement: if Y omits two consecutive
distances d−1 and d, Y and Y+d are disjoint and leave at least
|Y|/d extra sites. -/

open Finset
open scoped Classical
variable {Y I : Finset ℕ} {d R : ℕ}

def doubleGap (Y : Finset ℕ) (d : ℕ) :=
  ∀ y ∈ Y, ∀ v ∈ Y, v+d ≠ y ∧ v+d ≠ y+1

theorem spare (h : doubleGap Y d) {y : ℕ} (hy : y ∈ Y) :
    ∃ t < d, y+t+1 ∉ Y ∪ Y.image (d + ·) := by
  have he : ∃ t, y+t ∉ Y := ⟨d,fun ht => (h _ ht _ hy).1 rfl⟩
  let t := Nat.find he
  have ht : y+t ∉ Y := Nat.find_spec he
  have hp : 0 < t := by
    by_contra! hle
    rw [show t = 0 by omega,add_zero] at ht
    exact ht hy
  have hm : t ≤ d := Nat.find_min' he (fun hu => (h _ hu _ hy).1 rfl)
  have hh : y+(t-1) ∈ Y :=
    by_contra fun hn => Nat.find_min he (show t-1 < t by omega) hn
  refine ⟨t-1,by omega,fun hu => ?_⟩
  rcases mem_union.mp hu with h1|h2
  · rw [show y+(t-1)+1 = y+t by omega] at h1
    exact ht h1
  obtain ⟨v,hv,heq⟩ := mem_image.mp h2
  exact (h _ hh _ hv).2 (by omega)

theorem deficit (h : doubleGap Y d) (hd : d ≤ R)
    (hi : ∀ y ∈ Y, ∀ t ≤ d, y+t ∈ I) :
    (2*R+1)*Y.card ≤ R*I.card := by
  let V := Y.image (d + ·)
  let Z := Y ∪ V
  let H := I \ Z
  have dis : Disjoint Y V := by
    refine disjoint_left.mpr ?_
    intro z h1 h2
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h2
    exact (h _ h1 _ hv).1 (Nat.add_comm ..)
  have hz : Z.card = Y.card+Y.card := by
    rw [show Z = Y ∪ V from rfl,card_union_of_disjoint dis]
    exact congrArg (Y.card+·) (card_image_of_injective _ (fun _ _ hp => Nat.add_left_cancel hp))
  have hs : Z ⊆ I := by
    intro z he
    rcases mem_union.mp he with h1|h2
    · simpa only [add_zero] using hi _ h1 0 (Nat.zero_le _)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h2
    rw [Nat.add_comm]
    exact hi _ hv _ le_rfl
  have ht : H.card + Z.card = I.card := card_sdiff_add_card_eq_card hs
  have hsub : Y ⊆ (H ×ˢ range R).image (fun p => p.1 - (p.2+1)) := by
    intro y hy
    obtain ⟨t,hu,ho⟩ := spare h hy
    have hm : y+t+1 ∈ H := by
      apply mem_sdiff.mpr
      exact ⟨by rw [Nat.add_assoc];exact hi _ hy _ hu,ho⟩
    exact mem_image.mpr ⟨(y+t+1,t),mem_product.mpr ⟨hm,mem_range.mpr (hu.trans_le hd)⟩,
      by dsimp only;omega⟩
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_product,card_range] at hc
  rw [← ht,hz]
  linarith only [hc]

end Erdos332.Quota.Law.Fixed.Inspection.Tail
