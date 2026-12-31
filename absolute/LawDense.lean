import LawThin

/-! Classical positive upper Banach density by disjoint translates
of a tail. This direction is included to make the budget split exact. -/
namespace Erdos332.Quota.Law
open Finset
open scoped Classical
set_option autoImplicit false

def apart (B : Set ℕ) (F : Finset ℕ) : Prop :=
  ∀ i ∈ F, ∀ j ∈ F, i < j → ((j-i : ℕ) : ℤ) ∉ D_A B

variable {B : Set ℕ} {F : Finset ℕ}

theorem apart_sets (h : ¬HasBoundedGaps (D_A B)) (k : ℕ) :
    ∃ F, F.card = k ∧ apart B F := by
  induction k with
  | zero => exact ⟨∅,rfl,by simp [apart]⟩
  | succ k ih =>
    obtain ⟨F,hF,ha⟩ := ih
    let r := F.sup id
    have hh : ¬exactWidth B (r+1) := fun hw => h ⟨_,Nat.succ_pos _,hw⟩
    rw [unsigned (Nat.succ_pos _)] at hh
    push Not at hh
    obtain ⟨z,hz,hz'⟩ := hh
    have hu (i : ℕ) (hi : i ∈ F) : i ≤ r := le_sup (f := id) hi
    have hn : z+r ∉ F := fun he => (not_lt_of_ge (hu _ he)) (by omega)
    refine ⟨insert (z+r) F,by rw [card_insert_of_notMem hn,hF],?_⟩
    intro i hi j hj hij
    rcases mem_insert.mp hi with rfl|h1
    · rcases mem_insert.mp hj with rfl|h2
      · omega
      have := hu _ h2
      omega
    rcases mem_insert.mp hj with rfl|h2
    · have := hu _ h1
      intro hd
      have hh := hz' (z+r-i) hd (by omega)
      omega
    exact ha _ h1 _ h2 hij

theorem limit_sum (h : apart B F) :
    ∃ C, ∀ z l, F.card * (points B z l).card ≤ l + C := by
  let r := F.sup id
  let T := {d : ℕ | (d : ℤ) ∉ D_A B}
  have hav : avoids B T := fun _ h => h
  obtain ⟨a,ha⟩ := cutoff hav r
  have hr (i : ℕ) (hi : i ∈ F) : i ≤ r := le_sup (f := id) hi
  refine ⟨r+F.card*a,?_⟩
  intro z l
  let S := points B z l
  let X := S.filter (a ≤ ·)
  have he : S.card ≤ X.card+a := by
    have hsub : S ⊆ X ∪ range a := by
      intro x hx
      rcases le_or_gt a x with h'|h'
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,h'⟩)
      exact mem_union_right _ (mem_range.mpr h')
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [card_range]))
  have hi {i j x y : ℕ} (h1 : i ∈ F) (h2 : j ∈ F) (h3 : x ∈ X) (h4 : y ∈ X)
      (hx : i+x = j+y) (hlt : i < j) : False := by
    obtain ⟨hx1,hx2⟩ := mem_filter.mp h3
    obtain ⟨hy1,hy2⟩ := mem_filter.mp h4
    have hu := hr j h2
    apply ha y (mem_filter.mp hy1).2 x (mem_filter.mp hx1).2 hy2 hx2 (by omega) (by omega)
    rw [show x-y = j-i by omega]
    exact h i h1 j h2 hlt
  have hh : (F ×ˢ X).card ≤ (Ico z (z+l+r)).card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 + p.2)
    · rintro ⟨i,x⟩ hx
      obtain ⟨hi,hx'⟩ := mem_product.mp hx
      obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp (mem_filter.mp hx').1).1
      have := hr i hi
      exact mem_Ico.mpr ⟨by dsimp;omega,by dsimp;omega⟩
    rintro ⟨i,x⟩ hx ⟨j,y⟩ hy heq
    obtain ⟨h1,h3⟩ := mem_product.mp hx
    obtain ⟨h2,h4⟩ := mem_product.mp hy
    dsimp at heq
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (hi h1 h2 h3 h4 heq hij).elim
    · exact Prod.ext hij (by dsimp;omega)
    exact (hi h2 h1 h4 h3 heq.symm hij).elim
  rw [card_product,Nat.card_Ico] at hh
  apply le_trans (Nat.mul_le_mul_left F.card he)
  rw [Nat.mul_add]
  omega

theorem density_good (h : ¬nullDensity B) : HasBoundedGaps (D_A B) := by
  by_contra hn
  apply h
  intro k hk
  obtain ⟨F,hF,ha⟩ := apart_sets hn (2*k)
  obtain ⟨C,hC⟩ := limit_sum ha
  refine ⟨C,?_⟩
  intro l hl z
  have hh := hC z l
  rw [hF,Nat.mul_assoc] at hh
  omega

end Erdos332.Quota.Law
