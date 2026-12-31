import EraseAverage

/-! Recurrent bounded cliques and finite clique caps on tails. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

def clique (T : Set ℕ) (H : ℕ) (X : Finset ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x < y → y-x ≤ H ∧ y-x ∈ T

def cap (T : Set ℕ) (H : ℕ) (X : Finset ℕ) (k : ℕ) : Prop :=
  ∀ S ⊆ X, clique T H S → S.card ≤ k

def controlled (T : Set ℕ) (H : ℕ) (U : Set ℕ) (X : Finset ℕ) : Prop :=
  ∀ S ⊆ X, ∀ k, cap T H S k → colorable U S k

def late (A : Set ℕ) (u : ℕ) (X : Finset ℕ) : Prop :=
  ∀ x ∈ X, x ∈ A ∧ u ≤ x

def rich (A T : Set ℕ) (k : ℕ) : Prop :=
  ∃ H, ∀ u, ∃ X : Finset ℕ, late A u X ∧ clique T H X ∧ X.card = k

def rankAtLeast (A : Set ℕ) (k : ℕ) : Prop :=
  ∀ T, positive T → thick T → rich A T k

variable {T A U : Set ℕ} {S X Y : Finset ℕ} {h H k : ℕ}

theorem restrict_clique (hc : clique T h X) (hs : S ⊆ X) (hle : h ≤ H) : clique T H S := by
  intro x hx y hy hxy
  obtain ⟨hl,ht⟩ := hc x (hs hx) y (hs hy) hxy
  exact ⟨le_trans hl hle,ht⟩

theorem tail_cap (hn : ¬rich A T (k+1)) (H : ℕ) :
    ∃ N, ∀ X, late A N X → cap T H X k := by
  by_contra hb
  push Not at hb
  apply hn
  refine ⟨H,fun u => ?_⟩
  obtain ⟨X,hx,hf⟩ := hb u
  unfold cap at hf
  push Not at hf
  obtain ⟨Y,hy,hc,hl⟩ := hf
  obtain ⟨Z,hz,he⟩ := exists_subset_card_eq (show k+1 ≤ Y.card from hl)
  exact ⟨Z,fun x hh => hx x (hy (hz hh)),restrict_clique hc hz le_rfl,he⟩

theorem max_clique (T : Set ℕ) (H : ℕ) (X : Finset ℕ) :
    ∃ Y ⊆ X, clique T H Y ∧ cap T H X Y.card := by
  have ne : (X.powerset.filter (clique T H)).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [clique]⟩⟩
  obtain ⟨Y,hY,hm⟩ := exists_max_image _ Finset.card ne
  exact ⟨Y,mem_powerset.mp (mem_filter.mp hY).1,(mem_filter.mp hY).2,
    fun Z hZ hf => hm Z (mem_filter.mpr ⟨mem_powerset.mpr hZ,hf⟩)⟩

theorem joined (hx : clique T H X) (hy : clique T H Y)
    (hxy : ∀ x ∈ X, ∀ y ∈ Y, x < y ∧ y-x ≤ H ∧ y-x ∈ T) :
    clique T H (X ∪ Y) ∧ (X ∪ Y).card = X.card + Y.card := by
  constructor
  · intro x hx' y hy' hl
    rcases mem_union.mp hx' with h|h <;> rcases mem_union.mp hy' with g|g
    · exact hx _ h _ g hl
    · exact (hxy _ h _ g).2
    · exact False.elim (not_lt_of_ge hl.le (hxy _ g _ h).1)
    · exact hy _ h _ g hl
  exact card_union_of_disjoint (disjoint_left.mpr (fun x h g => lt_irrefl x (hxy x h x g).1))

theorem empty_control (T : Set ℕ) (H : ℕ) (X : Finset ℕ) :
    controlled T H ∅ X := by
  intro S _ k hc
  refine ⟨fun _ => 0,fun x hx => ?_,by simp⟩
  have h := hc {x} (singleton_subset_iff.mpr hx) (by simp [clique])
  rw [card_singleton] at h
  change 0 < k
  omega

end Erdos332.Quota.Erase
