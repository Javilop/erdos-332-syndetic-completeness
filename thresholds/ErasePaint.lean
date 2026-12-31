import EraseClique

/-! Alternating ends of a palette along each chain of cells. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

def paint (k q i z : ℕ) := if (i/q)%2 = 0 then z else k-1-z

variable {T U V : Set ℕ} {S X : Finset ℕ} {q i j z w k h : ℕ}

theorem paint_lt (hz : z < k) : paint k q i z < k := by
  unfold paint
  split <;> omega

theorem paint_inj (hz : z < k) (hw : w < k) (hne : z ≠ w) :
    paint k q i z ≠ paint k q i w := by
  unfold paint
  split <;> omega

theorem paint_flip (hq : 0 < q) (hs : z + w + 2 ≤ k) :
    paint k q i z ≠ paint k q (i+q) w := by
  unfold paint
  rw [Nat.add_div_right i hq]
  split <;> split <;> omega

theorem extend (b : Band) (t : ℕ) (hb : b.broad T) (hh : h ≤ b.H)
    (hu : ∀ d ∈ U, d ≤ b.W) (hv : ∀ d ∈ V, d ∈ U ∨ b.near d)
    (hx : controlled T h U X) :
    controlled T b.H V (X.filter (fun x => ¬b.cut t x)) := by
  intro S hs k hc
  let F (i : ℕ) := S.filter (fun x => b.cell t x = i)
  have sub (i : ℕ) : F i ⊆ S := filter_subset _ _
  have ok {x : ℕ} (a : x ∈ S) : ¬b.cut t x := (mem_filter.mp (hs a)).2
  have inside {x : ℕ} (a : x ∈ S) : x ∈ F (b.cell t x) := mem_filter.mpr ⟨a,rfl⟩
  choose Y hy hcl hcap using fun i => max_clique T h (F i)
  choose f hf hg using fun i => hx (F i)
    (fun _ hx' => (mem_filter.mp (hs (sub i hx'))).1) (Y i).card (hcap i)
  have subY (i : ℕ) : Y i ⊆ S := fun _ h' => sub i (hy i h')
  have bound (i : ℕ) : (Y i).card ≤ k :=
    hc _ (subY i) (restrict_clique (hcl i) (Subset.refl _) hh)
  have pair (i : ℕ) : (Y i).card + (Y (i+b.q)).card ≤ k := by
    obtain ⟨hjoin,htotal⟩ := joined
      (restrict_clique (hcl i) (Subset.refl _) hh)
      (restrict_clique (hcl (i+b.q)) (Subset.refl _) hh)
      (fun x ax y ay => b.cross (t := t) (x := x) (y := y) hb (by
        rw [(mem_filter.mp (hy i ax)).2,(mem_filter.mp (hy (i+b.q) ay)).2]))
    rw [← htotal]
    exact hc _ (union_subset (subY i) (subY _)) hjoin
  refine ⟨fun x => paint k b.q (b.cell t x) (f (b.cell t x) x),?_,?_⟩
  · intro x a
    exact paint_lt (lt_of_lt_of_le (hf _ x (inside a)) (bound _))
  intro x a y d hxy hd
  have h1 := hf _ x (inside a)
  have h2 := hf _ y (inside d)
  dsimp only
  rcases hv _ hd with hsmall|hnear
  · have he := b.close_cell (ok a) (ok d) hxy (hu _ hsmall)
    have hmem := inside d
    rw [he] at hmem h2 ⊢
    exact paint_inj (lt_of_lt_of_le h1 (bound _)) (lt_of_lt_of_le h2 (bound _))
      (hg _ x (inside a) y hmem hxy hsmall)
  have he := b.near_cell (ok a) (ok d) hxy hnear
  rw [he] at h2 ⊢
  have h3 := pair (b.cell t x)
  exact paint_flip (by have := b.hq; omega) (by omega)

end Erdos332.Quota.Erase
