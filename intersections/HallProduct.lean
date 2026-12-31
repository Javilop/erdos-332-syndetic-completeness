import HallPentagon

/-! Thinning successive independent subsets gives a simple product guarantee. -/
namespace Erdos332.Quota.Hall
open Finset Erase
open scoped Classical
set_option autoImplicit false

variable {ι : Type*} {P : Finset ℕ} {U : ι → Set ℕ} {p q : ι → ℕ} {k : ℕ}

theorem restrict_ind {Y Z : Finset ℕ} {V : Set ℕ} (h : Erase.independent V Y)
    (hs : Z ⊆ Y) : Erase.independent V Z :=
  fun x hx y hy => h x (hs hx) y (hs hy)

theorem positive_product (hq : ∀ i, 0 < q i) (S : Finset ι) : 0 < ∏ j ∈ S, q j := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi]
    exact Nat.mul_pos (hq i) ih

theorem thin_many (hp : 0 < P.card) (hq : ∀ i, 0 < q i)
    (hl : ∀ i, light P (U i) (p i) (q i)) (S : Finset ι) :
    ∃ Y ⊆ P, 0 < Y.card ∧ (∀ i ∈ S, Erase.independent (U i) Y) ∧
      (∏ i ∈ S, p i)*P.card ≤ (∏ i ∈ S, q i)*Y.card ∧
      (S.Nonempty → (∏ i ∈ S, p i)*P.card < (∏ i ∈ S, q i)*Y.card) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨P,Subset.refl _,hp,by simp,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨Y,hy,hpos,hf,hb,_⟩ := ih
    obtain ⟨Z,hz,he,hc⟩ := hl i Y hy hpos
    have hh : 0 < Z.card := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at hc;omega)
    have hu : (∏ j ∈ insert i S, p j)*P.card < (∏ j ∈ insert i S, q j)*Z.card := by
      rw [prod_insert hi,prod_insert hi]
      have hq' : 0 < ∏ j ∈ S, q j := positive_product hq S
      calc
        _ = p i * ((∏ j ∈ S, p j)*P.card) := by ring
        _ ≤ p i * ((∏ j ∈ S, q j)*Y.card) := Nat.mul_le_mul_left _ hb
        _ = (∏ j ∈ S, q j) * (p i * Y.card) := by ring
        _ < (∏ j ∈ S, q j) * (q i * Z.card) := Nat.mul_lt_mul_of_pos_left hc hq'
        _ = _ := by ring
    refine ⟨Z,Subset.trans hz hy,hh,?_,hu.le,fun _ => hu⟩
    intro j hj
    rcases mem_insert.mp hj with h|h
    · rw [h]
      exact he
    exact restrict_ind (hf j h) hz

theorem product [Fintype ι] [Nonempty ι] (hk : 0 < k) (hq : ∀ i, 0 < q i)
    (h : (∏ i, q i) ≤ (∏ i, p i)*k) : barrier k p q := by
  rintro ⟨P,U,he,hc,hl⟩
  obtain ⟨Y,hy,_,hf,_,hs⟩ := thin_many (show 0 < P.card by omega) hq hl univ
  have hh : Y.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x h1 y h2
    rcases lt_trichotomy x y with hg|hg|hg
    · obtain ⟨i,hi⟩ := hc x (hy h1) y (hy h2) hg
      exact False.elim (hf i (mem_univ i) x h1 y h2 hg hi)
    · exact hg
    obtain ⟨i,hi⟩ := hc y (hy h2) x (hy h1) hg
    exact False.elim (hf i (mem_univ i) y h2 x h1 hg hi)
  have ht := hs univ_nonempty
  rw [he] at ht
  have hb := Nat.mul_le_mul_left (∏ i, q i) hh
  rw [Nat.mul_one] at hb
  exact (not_le_of_gt ht) (hb.trans h)

end Erdos332.Quota.Hall
