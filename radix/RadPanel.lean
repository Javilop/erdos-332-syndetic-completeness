import RadLoop

/-! Two neighboring tiles give a certificate in the ordinary block graph. -/
namespace Erdos332.Radix
open Erdos332.Orbit hiding circle
set_option autoImplicit false

variable {p m h : ℕ} {S A : Set ℕ} {u v : Prop}

def panel (A : Set ℕ) (p : ℕ) (S : Set ℕ) (u v : Prop) :=
  ∃ n, ∀ i < p, (n+i ∈ A ↔ u ∧ i ∈ S) ∧ (n+p+i ∈ A ↔ v ∧ i ∈ S)

theorem panel.matching {w : Tape} (H : panel A p S u v)
    (hu : ∀ i < p, w i = true ↔ u ∧ i ∈ S)
    (hv : ∀ i < p, w (p+i) = true ↔ v ∧ i ∈ S)
    (hh : h < p) {j : ℕ} (hj : j < p) :
    ∃ n, readAt w h j = readAt (bit A) h n := by
  obtain ⟨n,hn⟩ := H
  refine ⟨n+j,funext fun k => Bool.eq_iff_iff.mpr ?_⟩
  change (w (j+k.val) = true ↔ bit A (n+j+k.val) = true)
  rw [bit_true]
  by_cases hk : j+k.val < p
  · rw [add_assoc]
    exact (hu _ hk).trans (hn _ hk).1.symm
  let i := j+k.val-p
  have hi : i < p := by unfold i;omega
  rw [show n+j+k.val=n+p+i by unfold i;omega,show j+k.val=p+i by unfold i;omega]
  exact (hv _ hi).trans (hn _ hi).2.symm

theorem panel.single (t : Tile p S) (H : panel A p S True True) (hh : h < p) :
    legal (bit A) (circle p S) h := by
  intro j
  have he : readAt (circle p S) h j = readAt (circle p S) h (j%p) := by
    funext k
    apply Bool.eq_iff_iff.mpr
    simp only [readAt,circle_true,Nat.mod_add_mod]
  rw [he]
  apply H.matching _ _ hh (Nat.mod_lt j t.pos)
  · intro i hi
    simp [Nat.mod_eq_of_lt hi]
  intro i hi
  simp [Nat.add_mod_left,Nat.mod_eq_of_lt hi]

theorem panel.double (t : Tile p S) (H : panel A p S True False)
    (K : panel A p S False True) (hh : h < p) :
    legal (bit A) (circle (p+p) S) h := by
  let w := circle (p+p) S
  have wu (i : ℕ) (hi : i < p) : w i = true ↔ True ∧ i ∈ S := by
    simp [w,Nat.mod_eq_of_lt (show i < p+p by omega)]
  have wv (i : ℕ) (hi : i < p) : w (p+i) = true ↔ False ∧ i ∈ S := by
    have hn : p+i ∉ S := fun a => (not_lt_of_ge (Nat.le_add_right p i)) (t.lt a)
    simp [w,Nat.mod_eq_of_lt (show p+i < p+p by omega),hn]
  intro j
  have he : readAt w h j = readAt w h (j%(p+p)) := by
    funext k
    apply Bool.eq_iff_iff.mpr
    simp only [readAt,w,circle_true,Nat.mod_add_mod]
  change ∃ n, readAt w h j = _
  rw [he]
  by_cases hj : j%(p+p) < p
  · exact H.matching wu wv hh hj
  let r := j%(p+p)-p
  have hr : r < p := by have := Nat.mod_lt j (show 0 < p+p by omega);unfold r;omega
  have hm : readAt w h (j%(p+p)) = readAt (fun i => w (p+i)) h r := by
    funext k
    change w _ = w _
    congr 1
    unfold r
    omega
  rw [hm]
  apply K.matching wv _ hh hr
  intro i hi
  rw [show p+(p+i)=i+(p+p) by omega]
  have hrep : w (i+(p+p)) = w i := circle_repeat _ _ _
  rw [hrep]
  exact wu i hi

end Erdos332.Radix
