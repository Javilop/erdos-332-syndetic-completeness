import HallProduct

/-! Every finite family at positive lower fractions, independent prefix shifts and bounded site errors. -/
namespace Erdos332.Quota.Hall
open Finset Erase
open scoped Classical
set_option autoImplicit false

variable {A X : Set ℕ} {e : ℕ → ℕ}

theorem correct_shift (e : ℕ → ℕ) (X : Set ℕ) (b z n : ℕ) :
    ∃ t, hits {i | e i+z ∈ near X b} n ≤
      (b+1)*hits {i | e i+t ∈ X} n := by
  let S := (range n).filter (fun i => e i+z ∈ near X b)
  let P (r i : ℕ) := e i+(z+r) ∈ X
  obtain ⟨r,_,hr⟩ := exists_max_image (range (b+1))
    (fun r => (S.filter (P r)).card) ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨z+r,?_⟩
  change S.card ≤ (b+1)*((range n).filter (P r)).card
  calc
    _ = ∑ _i ∈ S, 1 := card_eq_sum_ones _
    _ ≤ ∑ i ∈ S, ((range (b+1)).filter (fun j => P j i)).card := by
      apply sum_le_sum
      intro i hi
      obtain ⟨x,hx,hl,hh⟩ := (mem_filter.mp hi).2
      refine card_pos.mpr ⟨x-(e i+z),mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
      unfold P
      rwa [show e i+(z+(x-(e i+z))) = x by omega]
    _ = ∑ j ∈ range (b+1), (S.filter (P j)).card := (swap_counts P _ _).symm
    _ ≤ ∑ _j ∈ range (b+1), (S.filter (P r)).card := sum_le_sum hr
    _ = (b+1)*(S.filter (P r)).card := by simp
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (filter_subset _ _)))

theorem positive_rate (hx : movingAbove e 0 1 X) :
    ∃ k : ℕ, 0 < k ∧ shifted e 1 k X := by
  obtain ⟨b,c,hc,N,h⟩ := hx
  refine ⟨2*(c*(b+1)),Nat.mul_pos (by decide) (Nat.mul_pos hc (Nat.succ_pos _)),
    1,by decide,N,fun n hn => ?_⟩
  obtain ⟨z,hz⟩ := h n hn
  obtain ⟨t,ht⟩ := correct_shift e X b z n
  simp only [Nat.mul_zero,Nat.zero_add,one_mul,mul_one] at hz
  have hh := hz.trans (Nat.mul_le_mul_left c ht)
  refine ⟨t,?_⟩
  simp only [one_mul,show (1:ℕ)+1 = 2 from rfl,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hh

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem positive_joint (hr : ∀ k, rankAtLeast A (k+1)) (g : ℕ → ℕ)
    (B : ι → Set ℕ) (hx : ∀ i, movingAbove (sample g A) 0 1 (B i)) :
    jointly B := by
  choose q hq h using fun i => positive_rate (hx i)
  let k := ∏ i, q i
  have hk : 0 < k := positive_product hq univ
  have hb : barrier k (fun _ : ι => 1) q :=
    product hk hq (by simp [k])
  exact universal_rank hk (smaller_rank (hr k) (Nat.le_succ k)) g hq hb B h

theorem positive_iff (ha : cofinal A) (g : ℕ → ℕ) :
    attainable A 0 1 ↔ ∀ B : ι → Set ℕ,
      (∀ i, movingAbove (sample g A) 0 1 (B i)) → jointly B := by
  refine ⟨fun h => positive_joint ((at_zero _).mp h) g,?_⟩
  intro h
  refine ⟨_,sample_mono ha g,sample_inside ha g,fun X hx => ?_⟩
  obtain ⟨m,hm,hw⟩ := h (fun _ => X) (fun _ => movable_above hx)
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨m,hm,fun z => ?_⟩
  obtain ⟨d,hd,hl,hr⟩ := hw z
  exact ⟨d,hd i,hl,hr⟩

end Erdos332.Quota.Hall
