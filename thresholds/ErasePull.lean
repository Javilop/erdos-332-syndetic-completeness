import EraseTrim

/-! Pull finite independent sets back to arbitrary increasing lists. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

def rate (a b n : ℕ) := a*n / b

variable {T A U : Set ℕ} {a b k n u r j : ℕ} {B : ℕ → Band} {e : ℕ → ℕ}

theorem pullback {Z : Finset ℕ} (he : StrictMono e) (hz : Z ⊆ (Ico u n).image e)
    (hi : independent (stage B r) Z) (hb : tower T b B) :
    ∃ I ⊆ range n, free e (thin B) r I ∧ Z.card = I.card := by
  let I := (Ico u n).filter (fun i => e i ∈ Z)
  have heq : I.image e = Z := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi').2
    intro hx
    obtain ⟨i,hi',rfl⟩ := mem_image.mp (hz hx)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi',hx⟩,rfl⟩
  refine ⟨I,fun _ h => mem_range.mpr (mem_Ico.mp (mem_filter.mp h).1).2,?_,?_⟩
  · intro i h1 l h2 hil hr ht
    exact hi _ (mem_filter.mp h1).2 _ (mem_filter.mp h2).2 (he hil) (captured hb ht hr)
  rw [← heq,card_image_of_injective _ he.injective]

theorem budget {x z : ℕ} (hk : 0 < k) (hab : a*k < b)
    (hc : b*x ≤ b*k*z + x) : a*x ≤ b*z := by
  apply Nat.le_of_mul_le_mul_left _ hk
  have hh := Nat.mul_le_mul_right x (show a*k + 1 ≤ b from hab)
  nlinarith only [hh,hc]

theorem slack (hb : 0 < b) (hu : u ≤ n) (hl : j*a*u ≤ n) {z : ℕ}
    (h : a*(n-u) ≤ b*z) : j*rate a b n ≤ j*z+n := by
  have df : b * rate a b n ≤ a*n := Nat.mul_div_le _ _
  have hx : a*n ≤ b*z + a*u := by
    rw [← Nat.sub_add_cancel hu, Nat.mul_add]
    exact Nat.add_le_add_right h _
  apply Nat.le_of_mul_le_mul_left _ hb
  have hy : n ≤ b*n := Nat.le_mul_of_pos_left _ hb
  nlinarith only [Nat.mul_le_mul_left j (le_trans df hx),hl,hy]

theorem fit_below (he : StrictMono e) (ha : Set.range e ⊆ A)
    (hn : ¬rich A T (k+1)) (hk : 0 < k) (hab : a*k < b) (hb : tower T b B) :
    fits e (rate a b) (thin B) := by
  intro r j _
  obtain ⟨u,hu⟩ := tail_cap hn (height B r)
  refine ⟨u+j*a*u,fun n h => ?_⟩
  let X := (Ico u n).image e
  have hx : late A u X := by
    intro x h'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
    exact ⟨ha ⟨i,rfl⟩,le_trans (mem_Ico.mp hi).1 (he.id_le _)⟩
  obtain ⟨Z,hz,hi,hc⟩ := keep hb hk (hu X hx)
  obtain ⟨I,hI,hf,heq⟩ := pullback he hz hi hb
  have hn' := budget hk hab hc
  unfold X at hn'
  rw [card_image_of_injective _ he.injective,Nat.card_Ico,heq] at hn'
  exact ⟨I,hI,hf,slack (by omega) (by omega) (by omega) hn'⟩

end Erdos332.Quota.Erase
