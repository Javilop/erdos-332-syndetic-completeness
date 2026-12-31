import EraseRank

/-! One explicit family of reference sets. The parameter zero removes the size cap. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

def allowed (k n : ℕ) := n ≤ k ∨ k = 0

def translate (u : ℕ) (X : Finset ℕ) := X.image (u + ·)

noncomputable def piece (k t : ℕ) :=
  let X := mask t
  if admissible X ∧ allowed k X.card then X else ∅

noncomputable def anchor (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => anchor k t + (piece k t).sup id + (t+1)*(t+1) + 1

noncomputable def cluster (k t : ℕ) := translate (anchor k t) (piece k t)

def model (k : ℕ) : Set ℕ := {x | ∃ t, x ∈ cluster k t}

variable {T : Set ℕ} {X : Finset ℕ} {u k l s t x y : ℕ}

theorem translate_card (u : ℕ) (X : Finset ℕ) : (translate u X).card = X.card :=
  card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)

theorem translate_clique {H : ℕ} (h : clique T H X) (u : ℕ) : clique T H (translate u X) := by
  intro x hx y hy hxy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rw [Nat.add_sub_add_left]
  exact h i hi j hj (by omega)

theorem anchor_mono (k : ℕ) : StrictMono (anchor k) := by
  refine strictMono_nat_of_lt_succ ?_
  intro t
  rw [anchor]
  omega

theorem in_cluster (h : x ∈ cluster k t) :
    anchor k t ≤ x ∧ x+(t+1)*(t+1) < anchor k (t+1) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have hh : i ≤ (piece k t).sup id := le_sup (f := id) hi
  rw [anchor]
  omega

theorem cluster_apart (h : s < t) (k : ℕ) : apart (s+1) (cluster k s) (cluster k t) := by
  intro x hx y hy
  exact lt_of_lt_of_le (in_cluster hx).2 (le_trans ((anchor_mono k).monotone h) (in_cluster hy).1)

theorem cluster_late (h : x ∈ cluster k t) (hu : anchor k u ≤ x) : u ≤ t := by
  by_contra hn
  have hl := le_trans ((anchor_mono k).monotone (show t+1 ≤ u by omega)) hu
  have := (in_cluster h).2
  omega

theorem piece_valid (k t : ℕ) : admissible (piece k t) ∧ allowed k (piece k t).card := by
  unfold piece
  dsimp only
  split
  · assumption
  exact ⟨Or.inr (by simp),Or.inl (by simp)⟩

theorem cluster_valid (k t : ℕ) : admissible (cluster k t) ∧ allowed k (cluster k t).card := by
  obtain ⟨h,h'⟩ := piece_valid k t
  unfold cluster admissible
  rw [translate_card]
  refine ⟨?_,h'⟩
  rcases h with h|h
  · left
    intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [Nat.add_sub_add_left]
    exact h i hi j hj (by omega)
  exact Or.inr h

theorem copies (ha : admissible X) (hk : allowed k X.card) (u : ℕ) :
    ∃ v ≥ u, late (model k) u (translate v X) := by
  obtain ⟨t,ht,_,hm⟩ := later (by decide : 0 < 1) X u
  have hp : piece k t = X := by simp [piece,hm,ha,hk]
  have hv := le_trans ht ((anchor_mono k).id_le t)
  refine ⟨anchor k t,hv,fun x hx => ?_⟩
  have hc : x ∈ cluster k t := by unfold cluster; rwa [hp]
  exact ⟨⟨t,hc⟩,le_trans hv (in_cluster hc).1⟩

end Erdos332.Quota.Erase
