import EraseSparse

/-! Density on the preselected list forces a difference from any given thick set. -/
namespace Erdos332.Quota.Erase
open Finset
open scoped Classical
set_option autoImplicit false

variable {A T X : Set ℕ} {a b k p q t u l c : ℕ}

theorem finite_block (ha : cofinal A) (g : ℕ → ℕ)
    (hv : available A (size t) (mask t)) (hf : (↑(mask t) : Set ℕ) ⊆ T)
    (hx : ∀ x ∈ X, ∀ y ∈ X, u ≤ x → u ≤ y → x < y → y-x ≤ (mask t).sup id → y-x ∉ T)
    (hu : u ≤ t) :
    size t * hits (sample g A ⁻¹' X) (prior (t+1)) ≤ size t * prior t + lengthAt t := by
  let e := sample g A
  let I := (Ico (prior t) (prior (t+1))).filter (· ∈ e ⁻¹' X)
  have he := sample_mono ha g
  have h1 {x : ℕ} (h : x ∈ I.image e) : x ∈ block g A t ∧ x ∈ X ∧ u ≤ x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hl,hh⟩ := mem_Ico.mp (mem_filter.mp hi).1
    have hc := inside_block ha g i
    rw [clock_eq hl hh] at hc
    exact ⟨hc,(mem_filter.mp hi).2,le_trans hu
      (le_trans (prior_strict.id_le _) (le_trans hl (he.id_le i)))⟩
  have h2 : independent (↑(mask t)) (I.image e) := by
    intro x h y h' hxy hd
    exact hx x (h1 h).2.1 y (h1 h').2.1 (h1 h).2.2 (h1 h').2.2 hxy
      (le_sup (f := id) (show y-x ∈ mask t from hd)) (hf hd)
  have h3 := batch_press (u := gate g A t) ha hv (I.image e) (fun _ h => (h1 h).1) h2
  change size t * (I.image e).card ≤ (block g A t).card at h3
  rw [card_image_of_injective _ he.injective,(block_spec ha g t).2.1] at h3
  have h4 : hits (e ⁻¹' X) (prior t) ≤ prior t :=
    le_trans (card_filter_le _ _) (card_range _).le
  rw [hits_split _ (prior_strict.monotone (Nat.le_succ t)),Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h4) h3

theorem squeeze (hk : 0 < k) (h : b < a*k) (ht : b ≤ t)
    (hl : l = (t+1)*(u+1)*k) {v : ℕ} (hh : a*(u+l) ≤ b*v) (hm : k*v ≤ k*u+l) :
    False := by
  have he : b*k*u < l := by
    rw [hl,show b*k*u = b*u*k by ring]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (Nat.mul_le_mul_right u ht)
      (by rw [Nat.succ_mul,Nat.mul_succ]; omega)) hk
  nlinarith only [he,Nat.mul_le_mul_right l (show b+1 ≤ a*k from h),
    Nat.mul_le_mul_left k hh,Nat.mul_le_mul_left b hm,Nat.zero_le (k*a*u)]

theorem force_rank (ha : cofinal A) (g : ℕ → ℕ) (hk : 0 < k) (hr : rankAtLeast A k)
    (h : b < a*k) (hx : ∃ N, ∀ n ≥ N, a*n ≤ b*hits (sample g A ⁻¹' X) n) :
    HasBoundedGaps (D_A X) := by
  by_contra hn
  obtain ⟨T,hp,ht,hu⟩ := (obstruction X).mp hn
  obtain ⟨F,hF,hv⟩ := extract hr hp ht
  obtain ⟨u,hcut⟩ := cutoff hu (F.sup id)
  obtain ⟨N,hN⟩ := hx
  obtain ⟨t,ht',he,hm⟩ := later hk F (u+b+N)
  have hreq : available A (size t) (mask t) := by rw [he,hm]; exact hv
  rw [← hm] at hF hcut
  have h1 := finite_block ha g hreq hF hcut (by omega)
  rw [he] at h1
  have h2 := hN (prior (t+1)) (le_trans (by omega : N ≤ t+1) (prior_strict.id_le _))
  rw [prior_succ] at h2 h1
  exact squeeze (t := t) hk h (by omega) (by unfold lengthAt;rw [he]) h2 h1

theorem choose_rank (hq : 0 < q) :
    ∃ k : ℕ, k*p < q ∧ c*q < (c*p+1)*(k+1) := by
  let k := (c*q)/(c*p+1)
  have h1 : (c*p+1)*k ≤ c*q := Nat.mul_div_le _ _
  refine ⟨k,?_,Nat.lt_mul_div_succ _ (Nat.succ_pos _)⟩
  by_cases h : k = 0
  · simpa only [h,zero_mul] using hq
  apply Nat.lt_of_mul_lt_mul_left (a := c)
  nlinarith only [h1,Nat.pos_of_ne_zero h]

theorem universal (ha : cofinal A) (g : ℕ → ℕ) (hq : 0 < q) (h : threshold A p q) :
    sound (sample g A) p q := by
  rintro X ⟨c,_,hx⟩
  obtain ⟨k,hk,hb⟩ := choose_rank (p := p) (c := c) hq
  exact force_rank ha g (Nat.succ_pos k) (h k hk) hb hx

end Erdos332.Quota.Erase
