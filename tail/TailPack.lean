import TailSound

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! A set missing one interval at each rung has 2^k disjoint
translates inside its R-neighbourhood. -/

open Finset
open scoped Classical

def span (r : ℕ) := 2*r+1

def rich (X : Finset ℕ) (t w : ℕ) :=
  ∀ z, z+w ≤ t → ∃ i ≥ z, i < z+w ∧ ∃ x ∈ X, x+(i+1) ∈ X

def inside (Y X : Finset ℕ) (r : ℕ) :=
  ∀ y ∈ Y, ∃ x ∈ X, x ≤ y ∧ y ≤ x+r

theorem twice {X Y : Finset ℕ} {t r : ℕ} (hy : inside Y X r)
    (h : ¬rich X t (span r)) : ∃ Z, inside Z X t ∧ Z.card = Y.card*2 := by
  unfold rich span at h
  push Not at h
  obtain ⟨z,hz,hg⟩ := h
  let d := z+r+1
  let W := Y.image (d + ·)
  have he : W.card = Y.card := card_image_of_injective _ (fun _ _ hp => Nat.add_left_cancel hp)
  have hd : Disjoint Y W := by
    refine disjoint_left.mpr ?_
    intro y h1 h2
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h2
    obtain ⟨a,ha,ha1,ha2⟩ := hy p hp
    obtain ⟨b,hb,hb1,hb2⟩ := hy (d+p) h1
    have hu : b = a+(b-a-1+1) := by unfold d at *; omega
    apply hg (b-a-1) (by unfold d at *; omega) (by unfold d at *; omega) a ha
    rw [← hu]
    exact hb
  refine ⟨Y ∪ W,?_,by rw [card_union_of_disjoint hd,he,mul_two]⟩
  intro y hxy
  rcases mem_union.mp hxy with h1|h2
  · obtain ⟨x,hx,hx1,hx2⟩ := hy y h1
    exact ⟨x,hx,hx1,by omega⟩
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h2
  obtain ⟨x,hx,hx1,hx2⟩ := hy p hp
  exact ⟨x,hx,by omega,by unfold d; omega⟩

theorem packed {s : ℕ → ℕ} {k : ℕ} {X : Finset ℕ} (hz : s 0 = 0)
    (h : ∀ i < k, ¬rich X (s (i+1)) (span (s i))) :
    ∃ Y, inside Y X (s k) ∧ Y.card = 2^k*X.card := by
  induction k with
  | zero =>
    exact ⟨X,fun x hx => ⟨x,hx,le_rfl,by rw [hz,Nat.add_zero]⟩,by simp⟩
  | succ k ih =>
    obtain ⟨Y,hy,hc⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨Z,hz,he⟩ := twice hy (h k (by omega))
    exact ⟨Z,hz,by rw [he,hc,pow_succ];ring⟩

def heavy (X : Finset ℕ) (k R : ℕ) :=
  ∃ a b : ℕ, a ≤ b ∧ (∀ x ∈ X, a ≤ x ∧ x < b) ∧ b+R < a+2^k*X.card

theorem populated {k R : ℕ} {X : Finset ℕ} (h : heavy X k R) : X.Nonempty := by
  obtain ⟨_,_,hl,_,hc⟩ := h
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.mul_zero] at hc
  omega

theorem one_level {s : ℕ → ℕ} {k R : ℕ} {X : Finset ℕ}
    (hs : valid k R s) (h : heavy X k R) :
    ∃ i < k, rich X (s (i+1)) (span (s i)) := by
  by_contra! hn
  obtain ⟨Y,hy,hc⟩ := packed hs.1 hn
  obtain ⟨a,b,hl,hx,hu⟩ := h
  have he : s k ≤ R := by
    cases k with
    | zero => rw [hs.1]; omega
    | succ k => exact (hs.2 k (by omega)).2
  have hi : Y ⊆ Ico a (b+R) := by
    intro y h1
    obtain ⟨x,h2,h3,h4⟩ := hy y h1
    obtain ⟨h5,h6⟩ := hx x h2
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hn' := card_le_card hi
  rw [hc,Nat.card_Ico] at hn'
  omega

end Erdos332.Quota.Law.Fixed.Inspection.Tail
