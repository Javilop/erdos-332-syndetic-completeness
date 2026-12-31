import HallSharp

/-! The sharp thresholds at ranks five and six come from the elementary triangle Ramsey argument. -/
namespace Erdos332.Quota.Hall
open Finset Erase
open scoped Classical
set_option autoImplicit false

variable {P X : Finset ℕ} {a b k : ℕ} {U V : Set ℕ}

theorem third_clique (h : light P U a b) (ha : b ≤ 3*a)
    (hx : X ⊆ P) (hc : 3 ≤ X.card)
    (he : ∀ x ∈ X, ∀ y ∈ X, x < y → y-x ∈ U) : False := by
  obtain ⟨Y,hy,hi,hl⟩ := h X hx (by omega)
  have hn : Y.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x h1 y h2
    rcases lt_trichotomy x y with hg|hg|hg
    · exact False.elim (hi x h1 y h2 hg (he x (hy h1) y (hy h2) hg))
    · exact hg
    exact False.elim (hi y h2 x h1 hg (he y (hy h2) x (hy h1) hg))
  nlinarith only [ha,hl,Nat.mul_le_mul_left b hn,Nat.mul_le_mul_left a hc]

def doubleCover (P : Finset ℕ) (U V : Set ℕ) :=
  ∀ x ∈ P, ∀ y ∈ P, x < y → y-x ∈ U ∨ y-x ∈ V

theorem swap (h : doubleCover P U V) : doubleCover P V U :=
  fun _ hx _ hy hxy => (h _ hx _ hy hxy).symm

theorem one_color (h : doubleCover P U V) (hu : light P U a b) (hv : light P V a b)
    (ha : b ≤ 3*a) {x : ℕ} (hx : x ∈ P) (hs : X ⊆ P)
    (hw : ∀ y ∈ X, x < y ∧ y-x ∈ U) : X.card ≤ 2 := by
  by_contra hb
  apply third_clique hv ha hs (by omega)
  intro y hy z hz hyz
  apply (h y (hs hy) z (hs hz) hyz).resolve_left
  intro hd
  have hxy := (hw y hy).1
  have hxz := (hw z hz).1
  have sub : ({x,y,z} : Finset ℕ) ⊆ P := by
    intro w hw'
    simp only [mem_insert,mem_singleton] at hw'
    rcases hw' with rfl|rfl|rfl
    · exact hx
    · exact hs hy
    exact hs hz
  have hc : ({x,y,z} : Finset ℕ).card = 3 := by
    rw [card_insert_of_notMem (by simp [hxy.ne,hxz.ne]),card_insert_of_notMem (by simp [hyz.ne])]
    rfl
  apply third_clique hu ha sub hc.ge
  intro r hr s ht hrs
  simp only [mem_insert,mem_singleton] at hr ht
  have h1 := (hw y hy).2
  have h2 := (hw z hz).2
  rcases hr with rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> first | assumption | omega

theorem six (ha : b ≤ 3*a) : barrier 6 (fun _ : Bool => a) (fun _ => b) := by
  rintro ⟨P,U,he,hc,hu⟩
  have h : doubleCover P (U false) (U true) := by
    intro x hx y hy hxy
    obtain ⟨i,hi⟩ := hc x hx y hy hxy
    cases i
    · exact Or.inl hi
    exact Or.inr hi
  have hn := card_pos.mp (show 0 < P.card by omega)
  let x := P.min' hn
  let W := P.erase x
  have hx : x ∈ P := min'_mem _ _
  have sub : W ⊆ P := erase_subset _ _
  have low (y : ℕ) (hy : y ∈ W) : x < y :=
    lt_of_le_of_ne (min'_le _ _ (sub hy)) (mem_erase.mp hy).1.symm
  let R (y : ℕ) := y-x ∈ U false
  have red := one_color (X := W.filter R) h (hu false) (hu true) ha hx
    (Subset.trans (filter_subset _ _) sub)
    (fun y hy => ⟨low y (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩)
  have blue := one_color (X := W.filter (fun y => ¬R y)) (swap h) (hu true) (hu false) ha hx
    (Subset.trans (filter_subset _ _) sub) (by
      intro y hy
      obtain ⟨h1,h2⟩ := mem_filter.mp hy
      exact ⟨low y h1,(h x hx y (sub h1) (low y h1)).resolve_left h2⟩)
  have hw : W.card = 5 := by rw [show W = P.erase x from rfl,card_erase_of_mem hx,he]
  have hh := @card_filter_add_card_filter_not ℕ W R _ _
  omega

theorem five (ha : 2*b ≤ 5*a) : barrier 5 (fun _ : Bool => a) (fun _ => b) := by
  rintro ⟨P,U,he,hc,hu⟩
  obtain ⟨X,hx,hi,hl⟩ := hu false P (Subset.refl _) (by omega)
  rw [he] at hl
  have hs : 3 ≤ X.card := by
    by_contra hn
    have := Nat.mul_le_mul_left b (show X.card ≤ 2 by omega)
    nlinarith only [ha,this,hl]
  apply third_clique (hu true) (show b ≤ 3*a by omega) hx hs
  intro x h1 y h2 hxy
  obtain ⟨i,hd⟩ := hc x (hx h1) y (hx h2) hxy
  cases i
  · exact False.elim (hi x h1 y h2 hxy hd)
  exact hd

end Erdos332.Quota.Hall
