import HallThird

/-! Twelve extremal colorings of the labelled pentagon are possible. One explicit choice suffices. -/
namespace Erdos332.Quota.Hall
open Finset Erase
open scoped Classical
set_option autoImplicit false

variable {P X : Finset ℕ} {a b k : ℕ} {U : Set ℕ}

theorem triple (hc : 3 ≤ X.card) : ∃ x ∈ X, ∃ y ∈ X, ∃ z ∈ X, x < y ∧ y < z := by
  have hn := card_pos.mp (show 0 < X.card by omega)
  let x := X.min' hn
  have hx : x ∈ X := min'_mem _ _
  have hh : 2 ≤ (X.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨_,y,hy,z,hz,hl,_⟩ := some_edge hh
  exact ⟨x,hx,y,(mem_erase.mp hy).2,z,(mem_erase.mp hz).2,
    lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hy).2) (mem_erase.mp hy).1.symm,hl⟩

theorem two_free {x y : ℕ} (hx : x ∈ X) (hy : y ∈ X) (h : x < y) (hu : y-x ∉ U) :
    ∃ Y ⊆ X, Erase.independent U Y ∧ Y.card = 2 := by
  refine ⟨{x,y},?_,?_,by rw [card_insert_of_notMem (by simp [h.ne])];rfl⟩
  · intro z hz
    rcases mem_insert.mp hz with he|he
    · exact he.symm ▸ hx
    rw [mem_singleton.mp he]
    exact hy
  intro i hi j hj hij
  simp only [mem_insert,mem_singleton] at hi hj
  rw [show i = x by omega,show j = y by omega]
  exact hu

theorem cycle_light (hf : ∀ i ∈ U, ∀ j ∈ U, i+j ∉ U)
    (hp : 2*a < b) (hq : a*P.card < b*2) : light P U a b := by
  intro X hx hh
  by_cases hc : X.card ≤ 2
  · obtain ⟨x,hx'⟩ := card_pos.mp hh
    refine ⟨{x},singleton_subset_iff.mpr hx',?_,?_⟩
    · intro i hi j hj hij
      rw [mem_singleton.mp hi,mem_singleton.mp hj] at hij
      exact False.elim (lt_irrefl _ hij)
    rw [card_singleton]
    nlinarith only [hp,Nat.mul_le_mul_left a hc]
  obtain ⟨x,h1,y,h2,z,h3,hxy,hyz⟩ := triple (show 3 ≤ X.card by omega)
  have he : ∃ Y ⊆ X, Erase.independent U Y ∧ Y.card = 2 := by
    by_cases h : y-x ∈ U
    · by_cases h' : z-y ∈ U
      · apply two_free h1 h3 (hxy.trans hyz)
        rw [show z-x = (y-x)+(z-y) by omega]
        exact hf _ h _ h'
      exact two_free h2 h3 hyz h'
    exact two_free h1 h2 hxy h
  obtain ⟨Y,hy,hi,he'⟩ := he
  exact ⟨Y,hy,hi,he'.symm ▸ (lt_of_le_of_lt (Nat.mul_le_mul_left a (card_le_card hx)) hq)⟩

def paintFive (i : Bool) : Set ℕ := if i then {2,3} else {1,4}

theorem below_cycle (hk : k ≤ 5) (ha : 2*a < b) (hb : a*k < b*2) :
    ¬barrier k (fun _ : Bool => a) (fun _ => b) := by
  intro h
  apply h
  refine ⟨range k,paintFive,card_range k,?_,?_⟩
  · intro x _ y hy hxy
    have := mem_range.mp hy
    by_cases h1 : y-x = 1 ∨ y-x = 4
    · exact ⟨false,by simpa [paintFive] using h1⟩
    exact ⟨true,by simp [paintFive]; omega⟩
  intro i
  apply cycle_light _ ha (by rw [card_range];exact hb)
  intro x hx y hy
  cases i <;> simp [paintFive] at hx hy ⊢ <;> omega

theorem six_sharp (a b : ℕ) (hl : b ≤ 3*a) (hh : 5*a < 2*b) :
    barrier 6 (fun _ : Bool => a) (fun _ => b) ∧
    ¬barrier 5 (fun _ : Bool => a) (fun _ => b) :=
  ⟨six hl,below_cycle le_rfl (by omega) (by omega)⟩

theorem five_sharp (a b : ℕ) (hl : 2*b ≤ 5*a) (hh : 2*a < b) :
    barrier 5 (fun _ : Bool => a) (fun _ => b) ∧
    ¬barrier 4 (fun _ : Bool => a) (fun _ => b) :=
  ⟨five hl,below_cycle (by decide) hh (by omega)⟩

end Erdos332.Quota.Hall
