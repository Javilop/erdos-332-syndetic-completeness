import HallLifts

/-! A sparse worst reference from a finite cover, with every signed difference recurring. -/
namespace Erdos332.Quota.Hall
open Finset Erase
open scoped Classical
set_option autoImplicit false

variable {ι : Type*}

def filtered (k : ℕ) (V : ι → Set ℕ) (p q : ι → ℕ) : Set ℕ :=
  {x | ∃ t, x ∈ cluster k t ∧ ∀ i, light (cluster k t) (V i) (p i) (q i)}

variable {k s : ℕ} {P X : Finset ℕ} {p q : ι → ℕ} {U V : ι → Set ℕ}

theorem filtered_sub : filtered k V p q ⊆ model k := by
  rintro _ ⟨t,h,_⟩
  exact ⟨t,h⟩

theorem filtered_sparse : zeroBanach (filtered k V p q) := by
  intro r hr
  obtain ⟨N,hN⟩ := model_sparse k r hr
  refine ⟨N,fun l hl z => le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (hN l hl z)⟩
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,filtered_sub (mem_filter.mp hx).2⟩

theorem filtered_copies (hx : admissible X) (hk : X.card ≤ k)
    (hu : ∀ i, light X (V i) (p i) (q i)) (u : ℕ) :
    ∃ v, late (filtered k V p q) u (translate v X) := by
  obtain ⟨t,ht,_,hm⟩ := later (by decide : 0 < 1) X u
  have hp : piece k t = X := by simp [piece,hm,hx,allowed,hk]
  have hv := le_trans ht ((anchor_mono k).id_le t)
  refine ⟨anchor k t,fun x h => ?_⟩
  have hc : x ∈ cluster k t := by unfold cluster; rwa [hp]
  refine ⟨⟨t,hc,fun i => ?_⟩,le_trans hv (in_cluster hc).1⟩
  unfold cluster
  rw [hp]
  apply light_image (hu i) (fun _ _ _ _ h' => Nat.add_lt_add_left h' _)
  intro x _ y _ _
  rw [Nat.add_sub_add_left]
  exact id

theorem filtered_low (hk : 0 < k) (i : ι) : ¬atMost (filtered k V p q) (V i) (p i) (q i) := by
  apply no_small (k := k)
  intro H
  refine ⟨anchor k (H+1),fun X hx hd => ?_⟩
  by_cases hn : X.Nonempty
  · obtain ⟨x,h⟩ := hn
    obtain ⟨⟨t,ht,hl⟩,hu⟩ := hx x h
    have hsub : X ⊆ cluster k t := by
      intro y hy
      obtain ⟨⟨j,hj,_⟩,hv⟩ := hx y hy
      have hh : H+1 ≤ (H+1)*(H+1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos H)
      have := hd _ h _ hy
      have := hd _ hy _ h
      rw [short_cluster ht hj hu hv (by omega) (by omega)]
      exact hj
    have hc := (cluster_valid k t).2
    unfold allowed at hc
    exact ⟨(card_le_card hsub).trans (hc.resolve_right (Nat.ne_of_gt hk)),light_sub (hl i) hsub⟩
  rw [not_nonempty_iff_eq_empty.mp hn]
  exact ⟨by simp,fun Y hy h => False.elim ((not_le_of_gt h) ((card_le_card hy).trans card_empty.le))⟩

theorem filtered_rank (hk : P.card = k) (hle : 2 ≤ k)
    (hu : ∀ i, light P (U i) (p i) (q i)) (s : ℕ) :
    rankAtLeast (filtered k (fun i => liftMask P s (U i)) p q) k := by
  intro T _ ht
  obtain ⟨f,hr,hf⟩ := lift_into ht k (Nat.succ_pos (P.sup id)) P (fun _ h => under h)
  have he : StrictMonoOn f P := by
    intro x hx y hy hxy
    have := (hf _ hx _ hy hxy).1
    omega
  have hcard : (P.image f).card = k := (card_image_iff.mpr he.injOn).trans hk
  have hl (i : ι) : light (P.image f) (liftMask P s (U i)) (p i) (q i) := by
    apply light_image (hu i) he
    intro x hx y hy hxy hd
    rw [← lift_transfers P s f he hr hx hy hxy]
    exact hd.2
  have hs : Erase.spaced k (P.image f) ∧ Erase.clique T ((P.image f).sup id) (P.image f) := by
    constructor <;> intro x hx y hy hxy <;>
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx <;>
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    · exact (hf _ ha _ hb ((he.lt_iff_lt ha hb).mp hxy)).1
    exact ⟨le_trans (Nat.sub_le _ _) (le_sup (f := id) (mem_image_of_mem f hb)),
      (hf _ ha _ hb ((he.lt_iff_lt ha hb).mp hxy)).2⟩
  refine ⟨(P.image f).sup id,fun u => ?_⟩
  obtain ⟨v,hv⟩ := filtered_copies (Or.inl (hcard.symm ▸ hs.1)) hcard.le hl u
  exact ⟨_,hv,translate_clique hs.2 v,by rw [translate_card,hcard]⟩

end Erdos332.Quota.Hall
