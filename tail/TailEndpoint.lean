import TailSpare
import TailDensity

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! At the last rung we can rule out equality. This gains
a factor of (2R+1)/(2R), more than the cutting error costs. -/

open Finset
open scoped Classical

variable {X Y : Finset ℕ} {r t k R : ℕ}

def broadSpan (r : ℕ) := if r = 0 then 1 else 2*r+2

theorem narrow {X : Finset ℕ} (h : rich X t (span r)) : rich X t (broadSpan r) := by
  have hh : span r ≤ broadSpan r := by unfold span broadSpan;split <;> omega
  intro z hz
  obtain ⟨i,hi,h1,h2⟩ := h z (by omega)
  exact ⟨i,hi,by omega,h2⟩

theorem last_gap (hr : 0 < r) (hy : inside Y X r) (h : ¬rich X t (broadSpan r)) :
    ∃ d, r+d ≤ t ∧ doubleGap Y d := by
  rw [broadSpan,ite_eq_right hr.ne'] at h
  unfold rich at h
  push Not at h
  obtain ⟨z,hz,h0⟩ := h
  let d := z+r+2
  refine ⟨d,by unfold d;omega,?_⟩
  intro y h1 v h2
  obtain ⟨b,hb,hb1,hb2⟩ := hy y h1
  obtain ⟨a,ha,ha1,ha2⟩ := hy v h2
  have hno : ¬(v+d = y ∨ v+d = y+1) := by
    intro he
    unfold d at he
    apply h0 (b-a-1) (by omega) (by omega) a ha
    rwa [show a+(b-a-1+1) = b by omega]
  exact ⟨fun h => hno (Or.inl h),fun h => hno (Or.inr h)⟩

def premium (k R : ℕ) := (2*R+1)*2^k

theorem last_level {s : ℕ → ℕ} (hk : 0 < k) (hs : valid (k+1) R s)
    (h : chunk X (2*R) (premium (k+1) R) R) :
    ∃ i < k+1, rich X (s (i+1)) (broadSpan (s i)) := by
  by_contra! hn
  obtain ⟨Y,hy,hc⟩ := packed (k := k) (X := X) hs.1
    (fun i hi hh => hn i (by omega) (narrow hh))
  have hr : 0 < s k := by
    have he := (hs.2 (k-1) (by omega)).1
    rw [Nat.sub_add_cancel hk] at he
    have := jump (s (k-1))
    omega
  obtain ⟨d,hd,hg⟩ := last_gap hr hy (hn k (by omega))
  have he := (hs.2 k (by omega)).2
  obtain ⟨a,b,hl,hx,hu⟩ := h
  have hi : ∀ y ∈ Y, ∀ j ≤ d, y+j ∈ Ico a (b+R) := by
    intro y hp j hj
    obtain ⟨x,ha,h1,h2⟩ := hy _ hp
    obtain ⟨h3,h4⟩ := hx x ha
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hh := deficit hg (by omega : d ≤ R) hi
  rw [hc,Nat.card_Ico] at hh
  have hsum : b+R-a+a = b+R := Nat.sub_add_cancel (by omega)
  have heq := congrArg (R*·) hsum
  unfold premium at hu
  rw [pow_succ] at hu
  linarith only [hu,hh,heq]

theorem endpoint_rule (hk : 2 ≤ k) :
    localRule (2*R) (premium k R) R k broadSpan := by
  refine ⟨fun r => ?_,fun s hs X h => ?_⟩
  · have := jump r
    unfold broadSpan
    split <;> omega
  cases k with
  | zero => omega
  | succ k => exact last_level (by omega) hs h

end Erdos332.Quota.Law.Fixed.Inspection.Tail
