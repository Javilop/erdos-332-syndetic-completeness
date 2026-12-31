import EraseDensity

/-! The reciprocal Hall ratio of the bounded configurations recurring arbitrarily far out. -/
namespace Erdos332.Quota.Hall
open Finset Erase
open scoped Classical
set_option autoImplicit false

/-- Every independent subset has relative size at most a/b, for b positive. -/
def cap (a b : ℕ) (U : Set ℕ) (X : Finset ℕ) :=
  ∀ Y ⊆ X, Erase.independent U Y → b*Y.card ≤ a*X.card

/-- A nonempty bounded shape witnessing the ratio occurs arbitrarily late.
Only finitely many shapes of diameter at most H exist up to translation. -/
def small (A U : Set ℕ) (a b : ℕ) :=
  ∃ k H : ℕ, 0 < k ∧ ∀ u, ∃ X, late A u X ∧ X.card = k ∧
    (∀ x ∈ X, ∀ y ∈ X, y-x ≤ H) ∧ cap a b U X

/-- The infimum of the independence ratios on recurring shapes is at most p/q.
All tests in this predicate are on the reference set alone. -/
def atMost (A U : Set ℕ) (p q : ℕ) :=
  ∀ c : ℕ, 0 < c → small A U (c*p+1) (c*q)

/-- Beyond every cutoff we can meet the finite request. -/
def supply (A : Set ℕ) (k a b : ℕ) (F : Finset ℕ) :=
  ∀ u, ∃ X, late A u X ∧ X.card = k ∧ cap a b (↑F) X

variable {X Y : Finset ℕ} {a b k : ℕ} {A U : Set ℕ} {F : Finset ℕ}

theorem extract_cap (h : small A U a b) :
    ∃ k : ℕ, 0 < k ∧ ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ U ∧ supply A k a b F := by
  obtain ⟨k,H,hk,hw⟩ := h
  let F := (range (H+1)).filter (· ∈ U)
  refine ⟨k,hk,F,fun _ hd => (mem_filter.mp hd).2,fun u => ?_⟩
  obtain ⟨X,hx,he,hl,hh⟩ := hw u
  refine ⟨X,hx,he,fun Y hy hi => hh Y hy ?_⟩
  intro x h₁ y h₂ hxy hd
  exact hi x h₁ y h₂ hxy (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (hl x (hy h₁) y (hy h₂))),hd⟩)

theorem cap_union (hx : cap a b U X) (hy : cap a b U Y) (h : Disjoint X Y) :
    cap a b U (X ∪ Y) := by
  intro Z hz hi
  have hc {S : Finset ℕ} : Erase.independent U (Z ∩ S) :=
    fun x ha y hb => hi x (mem_inter.mp ha).1 y (mem_inter.mp hb).1
  have hu : Z ⊆ (Z ∩ X) ∪ (Z ∩ Y) := by
    intro z hh
    rcases mem_union.mp (hz hh) with g|g
    · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hh,g⟩))
    exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨hh,g⟩))
  have hl := Nat.mul_le_mul_left b (le_trans (card_le_card hu) (card_union_le _ _))
  rw [card_union_of_disjoint h,Nat.mul_add]
  rw [Nat.mul_add] at hl
  exact le_trans hl (Nat.add_le_add (hx _ inter_subset_right hc) (hy _ inter_subset_right hc))

theorem repeat_cap (ha : supply A k a b F) (u n : ℕ) :
    ∃ X, eligible A u 0 (n*k) X ∧ cap a b (↑F) X := by
  induction n with
  | zero =>
    refine ⟨∅,⟨by simp [late],by simp,packed (by simp [Erase.spaced]) _⟩,?_⟩
    intro Y hy _
    have := card_le_card hy
    simp at this
    simp [this]
  | succ n ih =>
    obtain ⟨X,⟨hx,he,_⟩,hp⟩ := ih
    obtain ⟨Y,hy,hc,hq⟩ := ha (u + X.sup id + 1)
    have h : Disjoint X Y := by
      apply disjoint_left.mpr
      intro x h1 h2
      have hh : x ≤ X.sup id := le_sup (f := id) h1
      have := (hy x h2).2
      omega
    have hu : late A u (X ∪ Y) := by
      intro x h'
      rcases mem_union.mp h' with h'|h'
      · exact hx _ h'
      have hxy := hy _ h'
      exact ⟨hxy.1,by omega⟩
    refine ⟨X ∪ Y,⟨hu,?_,fun _ h1 h2 => False.elim (not_le_of_gt h1 h2)⟩,
      cap_union hp hq h⟩
    rw [card_union_of_disjoint h,he,hc,Nat.succ_mul]

end Erdos332.Quota.Hall
