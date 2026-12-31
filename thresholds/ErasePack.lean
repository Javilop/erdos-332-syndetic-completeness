import EraseLocal

/-! Repeat a finite configuration as many times as a prescribed clock requires. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

def available (A : Set ℕ) (k : ℕ) (F : Finset ℕ) :=
  ∀ u, ∃ X, late A u X ∧ X.card = k ∧ admissible X ∧ press k F X

def eligible (A : Set ℕ) (u s n : ℕ) (X : Finset ℕ) : Prop :=
  late A u X ∧ X.card = n ∧ localBound s X

variable {T A : Set ℕ} {u k s : ℕ} {F X : Finset ℕ}

theorem one_site (ha : cofinal A) : available A 1 ∅ := by
  intro u
  obtain ⟨x,hx,hl⟩ := ha u
  refine ⟨{x},by simpa [late] using And.intro hx hl,by simp,Or.inr (by simp),?_⟩
  intro Y hy _
  simpa only [one_mul] using card_le_card hy

theorem repeated (ha : available A k F) (u s n : ℕ) :
    ∃ X, eligible A u s (n*k) X ∧ press k F X := by
  induction n with
  | zero =>
    refine ⟨∅,⟨by simp [late],by simp,packed (by simp [spaced]) _⟩,?_⟩
    intro Y hy _
    have := card_le_card hy
    simp at this
    simp [this]
  | succ n ih =>
    obtain ⟨X,⟨hx,he,hl⟩,hp⟩ := ih
    obtain ⟨Y,hy,hc,hs,hq⟩ := ha (u + X.sup id + s*s + 1)
    have h : apart s X Y := by
      intro x h1 y h2
      have hh : x ≤ X.sup id := le_sup (f := id) h1
      have := (hy y h2).2
      omega
    have hu : late A u (X ∪ Y) := by
      intro x h'
      rcases mem_union.mp h' with h'|h'
      · exact hx _ h'
      have hxy := hy _ h'
      exact ⟨hxy.1,by omega⟩
    refine ⟨X ∪ Y,⟨hu,?_,local_union hl (admissible_local hs _) h⟩,
      press_union hp hq (apart_disjoint h)⟩
    rw [card_union_of_disjoint (apart_disjoint h),he,hc,Nat.succ_mul]

theorem fallback (ha : cofinal A) (u s n : ℕ) : ∃ X, eligible A u s n X := by
  obtain ⟨X,hx,_⟩ := repeated (one_site ha) u s n
  exact ⟨X,by simpa only [mul_one] using hx⟩

theorem far_thick (ht : thick T) (k : ℕ) : thick (T ∩ Set.Ici k) := by
  intro m hm
  obtain ⟨z,hz,h⟩ := ht (k+m) (by omega)
  refine ⟨z+k,by omega,fun d hl hr => ⟨h _ (by omega) (by omega),?_⟩⟩
  exact le_trans (Nat.le_add_left _ _) hl

theorem extract (hr : rankAtLeast A k) (hp : positive T) (ht : thick T) :
    ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ T ∧ available A k F := by
  obtain ⟨H,h⟩ := hr (T ∩ Set.Ici k) (fun d hd => hp d hd.1) (far_thick ht k)
  let F := (range (H+1)).filter (· ∈ T)
  refine ⟨F,fun _ hd => (mem_filter.mp hd).2,fun u => ?_⟩
  obtain ⟨X,hx,hc,he⟩ := h u
  refine ⟨X,hx,he,Or.inl (fun x h1 y h2 hxy => le_trans he.le (hc x h1 y h2 hxy).2.2),press_clique (s := H) ?_ he⟩
  intro x h1 y h2 hxy
  obtain ⟨hl,hd,_⟩ := hc x h1 y h2 hxy
  exact ⟨hl,mem_filter.mpr ⟨mem_range.mpr (by omega),hd⟩⟩

end Erdos332.Quota.Erase
