import EraseForce

/-! Classify all strict lower thresholds, including zero, with one common sampler. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

variable {A : Set ℕ} {p q k l : ℕ}

theorem smaller_rank (h : rankAtLeast A k) (hl : l ≤ k) : rankAtLeast A l := by
  intro T hp ht
  obtain ⟨H,hh⟩ := h T hp ht
  refine ⟨H,fun u => ?_⟩
  obtain ⟨X,hx,hc,he⟩ := hh u
  obtain ⟨Y,hy,hz⟩ := exists_subset_card_eq (le_trans hl he.ge)
  exact ⟨Y,fun x h' => hx x (hy h'),restrict_clique hc hy le_rfl,hz⟩

theorem has_sites (h : rankAtLeast A (k+1)) : cofinal A := by
  have ht : thick (Set.Ici (1 : ℕ)) :=
    fun m _ => ⟨1,by decide,fun _ hl _ => hl⟩
  obtain ⟨_,hh⟩ := h _ (fun d hd => (show 1 ≤ d from hd)) ht
  intro u
  obtain ⟨X,hx,_,he⟩ := hh u
  obtain ⟨x,h⟩ := card_pos.mp (show 0 < X.card from by omega)
  exact ⟨x,hx x h⟩

theorem threshold_sites (hq : 0 < q) (h : threshold A p q) : cofinal A :=
  has_sites (h 0 (by simpa only [zero_mul] using hq))

theorem exact_threshold (A : Set ℕ) (p : ℕ) (hq : 0 < q) :
    attainable A p q ↔ threshold A p q := by
  refine ⟨necessary,fun h => ?_⟩
  have ha := threshold_sites hq h
  exact ⟨_,sample_mono ha (fun _ => 0),sample_inside ha _,universal ha _ hq h⟩

theorem simultaneous (ha : cofinal A) (g : ℕ → ℕ) (p : ℕ) (hq : 0 < q) :
    sound (sample g A) p q ↔ attainable A p q := by
  refine ⟨fun h => ⟨_,sample_mono ha g,sample_inside ha g,h⟩,?_⟩
  exact fun h => universal ha g hq (necessary h)

theorem at_one_over (A : Set ℕ) (hk : 0 < k) :
    attainable A 1 k ↔ rankAtLeast A k := by
  rw [exact_threshold A 1 hk]
  refine ⟨fun h => ?_,fun h m hm => smaller_rank h (by omega)⟩
  have := h (k-1) (by omega)
  rwa [Nat.sub_add_cancel hk] at this

theorem at_zero (A : Set ℕ) :
    attainable A 0 1 ↔ ∀ k, rankAtLeast A (k+1) := by
  rw [exact_threshold A 0 (show 0 < 1 by decide)]
  simp [threshold]

theorem rank_two (h : HasBoundedGaps (D_A A)) : rankAtLeast A 2 := by
  intro T hp ht
  have hex : ∃ d ∈ T, (d : ℤ) ∈ D_A A := by
    by_contra hn
    exact (obstruction A).mpr ⟨T,hp,ht,fun d hd h' => hn ⟨d,hd,h'⟩⟩ h
  obtain ⟨d,hd,hD⟩ := hex
  have hp' := hp d hd
  refine ⟨d,fun u => ?_⟩
  obtain ⟨y,x,hy,hx,h1,h2,he⟩ := (mem_iff _ _).mp hD u
  have hxy : x < y := by omega
  refine ⟨{x,y},?_,?_,by simp [hxy.ne]⟩
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ⟨hx,h2⟩
    exact ⟨hy,h1⟩
  intro a ha b hb hab
  simp only [mem_insert,mem_singleton] at ha hb
  rw [show b-a = d by omega]
  exact ⟨le_rfl,hd⟩

theorem full_rate {e : ℕ → ℕ} (h : Set.range e ⊆ A) : above e 1 2 A := by
  have hall (i : ℕ) : i ∈ e ⁻¹' A := h ⟨_,rfl⟩
  exact ⟨1,by decide,0,fun n _ => by simp [hits,hall]⟩

theorem gap_iff (A : Set ℕ) : HasBoundedGaps (D_A A) ↔ attainable A 1 2 := by
  refine ⟨fun h => (at_one_over A (by decide : 0 < 2)).mpr (rank_two h),?_⟩
  rintro ⟨e,_,ha,hs⟩
  exact hs A (full_rate ha)

end Erdos332.Quota.Erase
