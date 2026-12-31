import EraseShapes

/-! At a late cutoff, every configuration of bounded diameter is confined to a single cluster. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

variable {X Y : Finset ℕ} {k r s t x y : ℕ}

theorem short_cluster (hx : x ∈ cluster k s) (hy : y ∈ cluster k t)
    (hl : anchor k r ≤ x) (hu : anchor k r ≤ y) (hd : y-x ≤ r*r) (hd' : x-y ≤ r*r) :
    s = t := by
  rcases lt_trichotomy s t with h|h|h
  · have := cluster_apart h k _ hx _ hy
    have hr : r ≤ s+1 := Nat.le_succ_of_le (cluster_late hx hl)
    have := Nat.mul_le_mul hr hr
    omega
  · exact h
  have := cluster_apart h k _ hy _ hx
  have hr : r ≤ t+1 := Nat.le_succ_of_le (cluster_late hy hu)
  have := Nat.mul_le_mul hr hr
  omega

theorem isolate (hl : late (model k) (anchor k r) X)
    (hd : ∀ x ∈ X, ∀ y ∈ X, y-x ≤ r*r) : ∃ t, X ⊆ cluster k t := by
  by_cases hn : X.Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨⟨t,ht⟩,hlx⟩ := hl x hx
    refine ⟨t,fun y hy => ?_⟩
    obtain ⟨⟨s,hs⟩,hly⟩ := hl y hy
    rw [short_cluster ht hs hlx hly (hd _ hx _ hy) (hd _ hy _ hx)]
    exact hs
  rw [not_nonempty_iff_eq_empty.mp hn]
  exact ⟨0,empty_subset _⟩

theorem model_sparse (k : ℕ) : zeroBanach (model k) := by
  apply zero_of_squares
  intro r hr
  refine ⟨anchor k r,fun z hz => ?_⟩
  let X := (Ico z (z+r*r)).filter (· ∈ model k)
  have hw (x : ℕ) (h : x ∈ X) := mem_Ico.mp (mem_filter.mp h).1
  have hl : late (model k) (anchor k r) X :=
    fun x h => ⟨(mem_filter.mp h).2,le_trans hz (hw x h).1⟩
  obtain ⟨t,ht⟩ := isolate hl (fun x hx y hy => by have := hw x hx; have := hw y hy; omega)
  exact admissible_local (cluster_valid k t).1 r _ hr le_rfl _ X ht hw

theorem model_upper (hk : 0 < k) : ¬ rankAtLeast (model k) (k+1) := by
  intro h
  have ht : thick (Set.Ici (1 : ℕ)) :=
    fun m _ => ⟨1,by decide,fun _ hl _ => hl⟩
  obtain ⟨H,hh⟩ := h _ (fun d hd => (show 1 ≤ d from hd)) ht
  obtain ⟨X,hx,hc,he⟩ := hh (anchor k (H+1))
  have hd : ∀ x ∈ X, ∀ y ∈ X, y-x ≤ (H+1)*(H+1) := by
    intro x ha y hb
    by_cases hxy : x < y
    · have := (hc x ha y hb hxy).1
      have : H+1 ≤ (H+1)*(H+1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    omega
  obtain ⟨t,ht'⟩ := isolate hx hd
  have ht'' := (cluster_valid k t).2
  unfold allowed at ht''
  have := card_le_card ht'
  omega

end Erdos332.Quota.Erase
