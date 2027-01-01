import TailExact
import TailBarrier

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! The depth two density threshold cannot be improved, even on
periodic inputs when all translations are allowed. The residue
pattern with q points per period 4q+40 misses both required runs. -/
open Finset
open scoped Classical

variable {A : Set ℕ} {R u N q a b m : ℕ}

theorem omitted (ha : ∀ x ∈ A, ∀ y ∈ A, x < y → y-x < a+1 ∨ a+m < y-x)
    (h : a+m ≤ b) : ¬stripe A N b m := by
  rintro ⟨x,⟨hx,_⟩,hp⟩
  obtain ⟨i,hi,hu,hm⟩ := hp a h
  have := ha _ (hx i (by omega)).2.2 _ hm (by omega)
  omega

theorem excluded {z : ℕ}
    (h1 : ∀ x ∈ A, ∀ y ∈ A, x < y → x+1 < y)
    (h2 : ∀ x ∈ A, ∀ y ∈ A, x < y → y-x < z+1 ∨ z+20 < y-x)
    (hR : z+20 ≤ R) : ¬test (trim A u) N 2 R := by
  let s (i : ℕ) := if i = 0 then 0 else if i = 1 then 1 else z+20
  have hs : valid 2 R s := by
    refine ⟨rfl,fun i hi => ?_⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact ⟨le_rfl,by change 1 ≤ R;omega⟩
    exact ⟨by change 20 ≤ z+20;omega,hR⟩
  intro ht
  have ht' := stronger (show trim A u ⊆ A from fun _ p => p.2) le_rfl ht
  obtain ⟨i,hi,he⟩ := ht' s hs
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · have hh : ∀ x ∈ A, ∀ y ∈ A, x < y → y-x < 0+1 ∨ 0+1 < y-x :=
      fun x hx y hy h => by have := h1 _ hx _ hy h; omega
    exact omitted hh le_rfl he
  exact omitted h2 le_rfl he

def maskPeriod (q : ℕ) := 4*q+40
def mask (q : ℕ) := {x : ℕ | ∃ n j : ℕ, j < q ∧ x = maskPeriod q*n+2*j}

theorem different_cell {n n' i j : ℕ} (h : n < n') (hi : i < q) :
    maskPeriod q*n+2*i+2*q+20 < maskPeriod q*n'+2*j := by
  have h1 := Nat.mul_le_mul_left (maskPeriod q) (show n+1 ≤ n' from h)
  rw [Nat.mul_succ] at h1
  unfold maskPeriod at *
  omega

theorem mask_displacement {x y : ℕ} (hx : x ∈ mask q) (hy : y ∈ mask q) (h : x < y) :
    x+1 < y ∧ (y-x < 2*q+1 ∨ 2*q+20 < y-x) := by
  obtain ⟨n,i,hi,rfl⟩ := hx
  obtain ⟨n',j,hj,rfl⟩ := hy
  rcases lt_trichotomy n n' with hl|hl|hl
  · have := different_cell (j := j) hl hi;omega
  · subst n';omega
  have := different_cell (j := i) hl hj;omega

theorem mask_failure (hR : 2*q+20 ≤ R) :
    ¬ test (trim (mask q) u) N 2 R :=
  excluded (fun _ hx _ hy h => (mask_displacement hx hy h).1)
    (fun _ hx _ hy h => (mask_displacement hx hy h).2) hR

theorem mask_runs (hq : 0 < q) : runs (mask q) := by
  refine ⟨maskPeriod q,by unfold maskPeriod;omega,fun _ => ⟨0,fun j _ => ⟨j,0,hq,?_⟩⟩⟩
  simp

theorem cycle_count (q n : ℕ) : hits (mask q) (maskPeriod q * n) = n*q := by
  let f (z : ℕ × ℕ) := maskPeriod q*z.1+2*z.2
  let X := (range n) ×ˢ (range q)
  have he : (range (maskPeriod q*n)).filter (· ∈ mask q) = X.image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨ha,b,i,hi,rfl⟩ := mem_filter.mp hx
      have hh := mem_range.mp ha
      have hb : b < n := by
        by_contra! h
        have := Nat.mul_le_mul_left (maskPeriod q) h
        omega
      exact mem_image.mpr ⟨(b,i),mem_product.mpr ⟨mem_range.mpr hb,mem_range.mpr hi⟩,rfl⟩
    intro hx
    obtain ⟨⟨b,i⟩,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨h1,h2⟩ := mem_product.mp hb
    have hi := mem_range.mp h2
    have hh := different_cell (j := 0) (mem_range.mp h1) hi
    refine mem_filter.mpr ⟨mem_range.mpr ?_,b,i,hi,rfl⟩
    unfold f
    dsimp only at *
    omega
  have inj : Set.InjOn f X := by
    rintro ⟨b,i⟩ h1 ⟨c,j⟩ h2 hh
    have hi := mem_range.mp (mem_product.mp h1).2
    have hj := mem_range.mp (mem_product.mp h2).2
    dsimp [f] at hh
    rcases lt_trichotomy b c with h|h|h
    · have := different_cell (j := j) h hi;omega
    · subst c
      rw [show i = j by omega]
    have := different_cell (j := i) h hj;omega
  unfold hits
  rw [he,card_image_of_injOn inj]
  simp [X]

end Erdos332.Quota.Law.Fixed.Inspection.Tail
