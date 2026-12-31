import HallCover
import Mathlib.Data.Nat.ModEq

/-! Place a prescribed finite graph of differences in any thick set, retaining all residue labels. -/
namespace Erdos332.Quota.Hall
open Finset Erase
open scoped Classical
set_option autoImplicit false

def edge (P : Finset ℕ) (d : ℕ) := ∃ x ∈ P, ∃ y ∈ P, x < y ∧ y-x = d
def modulus (P : Finset ℕ) := P.sup id + 1
noncomputable def redirect (P : Finset ℕ) (s d : ℕ) :=
  if edge P (d % modulus P) then d % modulus P else s
def liftMask (P : Finset ℕ) (s : ℕ) (U : Set ℕ) :=
  {d | 0 < d ∧ redirect P s d ∈ U}

variable {P X : Finset ℕ} {a b k s M : ℕ} {T U V : Set ℕ}

theorem some_edge (h : 2 ≤ P.card) : ∃ s, edge P s := by
  by_contra hn
  have hc : P.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    rcases lt_trichotomy x y with hl|he|hg
    · exact False.elim (hn ⟨y-x,x,hx,y,hy,hl,rfl⟩)
    · exact he
    exact False.elim (hn ⟨x-y,y,hy,x,hx,hg,rfl⟩)
  omega

theorem redirected (hs : edge P s) (d : ℕ) : edge P (redirect P s d) := by
  rw [redirect]
  split
  · assumption
  exact hs

theorem under {x : ℕ} (hx : x ∈ P) : x < modulus P :=
  Nat.lt_succ_of_le (le_sup (f := id) hx)

theorem lift_transfers (P : Finset ℕ) (s : ℕ) (f : ℕ → ℕ)
    (hf : StrictMonoOn f P) (hr : ∀ x ∈ P, f x ≡ x [MOD modulus P])
    {x y : ℕ} (hx : x ∈ P) (hy : y ∈ P) (hxy : x < y) :
    redirect P s (f y - f x) = y-x := by
  have h : (f y - f x) % modulus P = (y-x) % modulus P :=
    Nat.ModEq.sub (hf hx hy hxy).le hxy.le (hr y hy) (hr x hx)
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (under hy))] at h
  rw [redirect,h,ite_eq_left (show edge P (y-x) from ⟨x,hx,y,hy,hxy,rfl⟩)]

theorem lift_into (ht : thick T) (k : ℕ) (hm : 0 < M) (P : Finset ℕ)
    (hp : ∀ x ∈ P, x < M) :
    ∃ f : ℕ → ℕ, (∀ x ∈ P, f x ≡ x [MOD M]) ∧
      ∀ x ∈ P, ∀ y ∈ P, x < y → k ≤ f y - f x ∧ f y - f x ∈ T := by
  induction P using Finset.induction_on_max with
  | empty => exact ⟨id,by simp,by simp⟩
  | insert a P hmax ih =>
    obtain ⟨f,hr,hf⟩ := ih (fun x hx => hp x (mem_insert_of_mem hx))
    let L := P.sup f
    obtain ⟨z,_,hz⟩ := far_thick ht k (L+2*M) (by omega)
    let w := M*((z+L)/M+1)+a
    have hu := Nat.mul_div_le (z+L) M
    have hl := Nat.lt_mul_div_succ (z+L) hm
    have ha := hp a (mem_insert_self _ _)
    have hw : z+L ≤ w ∧ w < z+(L+2*M) := by
      unfold w
      rw [Nat.mul_add,Nat.mul_one]
      rw [Nat.mul_add,Nat.mul_one] at hl
      omega
    let g (x : ℕ) := if x = a then w else f x
    have hg (x : ℕ) (hx : x ∈ P) : g x = f x := ite_eq_right (hmax x hx).ne
    have hga : g a = w := ite_eq_left rfl
    refine ⟨g,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with h|h
      · rw [h,hga]
        simp [w,Nat.ModEq]
      rw [hg x h]
      exact hr x h
    intro x hx y hy hxy
    have hxa : x < a := by
      rcases mem_insert.mp hy with h|h
      · omega
      exact hxy.trans (hmax y h)
    have hxp := (mem_insert.mp hx).resolve_left hxa.ne
    rw [hg x hxp]
    rcases mem_insert.mp hy with h|h
    · rw [h,hga]
      have hxl : f x ≤ L := le_sup (f := f) hxp
      have hh := hz (w-f x) (by omega) (by omega)
      exact ⟨hh.2,hh.1⟩
    rw [hg y h]
    exact hf x hxp y h hxy

theorem light_image (h : light P U a b) {f : ℕ → ℕ} (hf : StrictMonoOn f P)
    (hr : ∀ x ∈ P, ∀ y ∈ P, x < y → f y - f x ∈ V → y-x ∈ U) :
    light (P.image f) V a b := by
  intro W hw he
  let S := P.filter (fun x => f x ∈ W)
  have hs : S ⊆ P := filter_subset _ _
  have hh : S.image f = W := by
    ext x
    constructor
    · intro h'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
      exact (mem_filter.mp hi).2
    intro h'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hw h')
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,h'⟩,rfl⟩
  have hc : W.card = S.card := by
    rw [← hh]
    exact card_image_iff.mpr (hf.injOn.mono (show (↑S : Set ℕ) ⊆ P from hs))
  obtain ⟨Y,hy,hi,hb⟩ := h S hs (by omega)
  refine ⟨Y.image f,hh ▸ image_subset_image hy,?_,?_⟩
  · intro x hx y hy' hxy hd
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hy'
    have h1 := hs (hy hi')
    have h2 := hs (hy hj')
    have hij := (hf.lt_iff_lt h1 h2).mp hxy
    exact hi _ hi' _ hj' hij (hr _ h1 _ h2 hij hd)
  rw [hc,card_image_iff.mpr (hf.injOn.mono (show (↑Y : Set ℕ) ⊆ P from Subset.trans hy hs))]
  exact hb

end Erdos332.Quota.Hall
