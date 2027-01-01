import TailPack

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! Turn local choices of different distances into a single
ordered strip. Reserve two sites in the list of blocks per position.
Within each complete group of w positions use the same central block
to choose the one hit that is needed. -/

open Finset
open scoped Classical

variable {i j b w m t R N : ℕ}

def roundDown (w i : ℕ) := w * (i / w)

theorem bucket (hw : 0 < w) (i : ℕ) :
    roundDown w i ≤ i ∧ i < roundDown w i + w := by
  have := Nat.mod_lt i hw
  have := Nat.div_add_mod i w
  unfold roundDown
  omega

theorem floor_eq (hw : 0 < w) (h : w ∣ b) (hi : b ≤ i) (hu : i < b+w) :
    roundDown w i = b := by
  obtain ⟨d,rfl⟩ := h
  have eq : i / w = d := by
    refine le_antisymm ?_ ?_
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hw,Nat.succ_mul,Nat.mul_comm d w]
      exact hu
    rw [Nat.le_div_iff_mul_le hw,Nat.mul_comm]
    exact hi
  rw [roundDown,eq]

theorem bucket_order (_hw : 0 < w) (hij : i < j) :
    roundDown w i = roundDown w j ∨ roundDown w i+w ≤ roundDown w j := by
  rcases Nat.eq_or_lt_of_le (show i / w ≤ j / w from Nat.div_le_div_right hij.le) with h|h
  · left; rw [roundDown,roundDown,h]
  right
  unfold roundDown
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ h

def slot (w : ℕ) (g : ℕ → ℕ) (i : ℕ) :=
  let b := roundDown w i
  if i < g b then b+i else if i = g b then 2*b+w-1 else b+w+i

theorem slot_mono {g : ℕ → ℕ} (hw : 0 < w) (hij : i < j) :
    slot w g i < slot w g j := by
  have h1 := bucket hw i
  have h2 := bucket hw j
  unfold slot
  dsimp only
  rcases bucket_order hw hij with he|he
  · rw [he] at *
    split_ifs <;> omega
  split_ifs <;> omega

theorem slot_lt_twice {g : ℕ → ℕ} (hw : 0 < w) (hi : i < t)
    (ht : ∀ b, t < b+w → g b = b+w) : slot w g i < 2*t := by
  have := bucket hw i
  unfold slot
  dsimp only
  by_cases hh : t < roundDown w i+w
  · rw [ht _ hh]
    split_ifs <;> omega
  split_ifs <;> omega

theorem block_inside (hw : 0 < w) (hm : 2*w ≤ m+1) (u : ℕ) :
    ∃ b ≥ u, w ∣ b ∧ b+w ≤ u+m := by
  by_cases h : u = 0
  · exact ⟨0,by omega,dvd_zero _,by omega⟩
  obtain ⟨i,hi,hu,hd⟩ := multiple (j := w) (u := u-1) hw (le_refl w)
  exact ⟨i+1,by omega,hd,by omega⟩

def rowOf (A : Set ℕ) (N R n : ℕ) (X : ℕ → Finset ℕ) :=
  (∀ a < n, (X a).Nonempty ∧ ∀ x ∈ X a, R ≤ x ∧ x+R < N ∧ x ∈ A) ∧
  ∀ a b, a < b → b < n → ∀ x ∈ X a, ∀ y ∈ X b, x+R < y

theorem assemble {A : Set ℕ} {X : ℕ → Finset ℕ} (hw : 0 < w)
    (hm : 2*w ≤ m+1) (ht : t ≤ R) (hx : rowOf A N R (2*t) X)
    (hr : ∀ a < 2*t, rich (X a) t w) : stripe A N t m := by
  have pick (b : ℕ) : ∃ l v : ℕ, (t < b+w → l = b+w) ∧
      (b+w ≤ t → b ≤ l ∧ l < b+w ∧ v ∈ X (2*b+w-1) ∧ v+(l+1) ∈ X (2*b+w-1)) := by
    by_cases h : b+w ≤ t
    · obtain ⟨l,h1,h2,v,h3,h4⟩ := hr (2*b+w-1) (by omega) b h
      exact ⟨l,v,by omega,fun _ => ⟨h1,h2,h3,h4⟩⟩
    exact ⟨b+w,0,fun _ => rfl,fun u => (h u).elim⟩
  choose g v hg using pick
  have hlt (i : ℕ) (hi : i < t) : slot w g i < 2*t :=
    slot_lt_twice hw hi (fun b => (hg b).1)
  have pickX (i : ℕ) : ∃ x, i < t → x ∈ X (slot w g i) ∧
      (i = g (roundDown w i) → x+(i+1) ∈ X (slot w g i)) := by
    by_cases hi : i < t
    · let b := roundDown w i
      by_cases he : i = g b
      · have hb : b+w ≤ t := le_of_not_gt (fun hn => by
          have := (hg b).1 hn
          have : i < b+w := (bucket hw i).2
          omega)
        have eq : slot w g i = 2*b+w-1 := by
          change (if i < g b then b+i else if i = g b then 2*b+w-1 else b+w+i) = _
          rw [ite_eq_right (not_lt.mpr he.ge),ite_eq_left he]
        obtain ⟨_,_,h1,h2⟩ := (hg b).2 hb
        exact ⟨v b,fun _ => by rw [eq]; exact ⟨h1,fun _ => he.symm ▸ h2⟩⟩
      obtain ⟨x,hh⟩ := (hx.1 _ (hlt i hi)).1
      exact ⟨x,fun _ => ⟨hh,fun he' => (he he').elim⟩⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose x hp using pickX
  refine ⟨x,⟨fun i hi => ?_,fun i j hij hj => ?_⟩,fun z hz => ?_⟩
  · obtain ⟨h1,h2,h3⟩ := (hx.1 _ (hlt i hi)).2 _ (hp i hi).1
    exact ⟨by omega,by omega,h3⟩
  · have := hx.2 _ _ (slot_mono hw hij) (hlt j hj)
      _ (hp i (by omega)).1 _ (hp j hj).1
    omega
  obtain ⟨b,hb,hd,hu⟩ := block_inside hw hm z
  obtain ⟨hl,hh,_⟩ := (hg b).2 (by omega)
  have he : g b = g (roundDown w (g b)) := by rw [floor_eq hw hd hl hh]
  have hi : g b < t := by omega
  exact ⟨g b,by omega,by omega,((hx.1 _ (hlt _ hi)).2 _ ((hp _ hi).2 he)).2.2⟩

end Erdos332.Quota.Law.Fixed.Inspection.Tail
