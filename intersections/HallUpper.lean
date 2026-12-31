import HallStream

/-! The list also works when each prefix is allowed an arbitrary nonnegative translation. -/
namespace Erdos332.Quota.Hall
open Finset Erase
open scoped Classical
set_option autoImplicit false

def shifted (e : ℕ → ℕ) (p q : ℕ) (X : Set ℕ) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∃ N, ∀ n ≥ N, ∃ z : ℕ,
    (c*p+1)*n ≤ (c*q)*hits {i | e i + z ∈ X} n

variable {A U X : Set ℕ} {e : ℕ → ℕ} {p q t u c : ℕ}

theorem shift_zero (h : above e p q X) : shifted e p q X := by
  obtain ⟨c,hc,N,hN⟩ := h
  exact ⟨c,hc,N,fun n hn => ⟨0,hN n hn⟩⟩

theorem finite_block (ha : cofinal A) (g : ℕ → ℕ)
    (hv : supply A (size t) (num t) (den t) (label t)) (hf : (↑(label t) : Set ℕ) ⊆ U)
    (hx : ∀ x ∈ X, ∀ y ∈ X, u ≤ x → u ≤ y → x < y → y-x ≤ (label t).sup id → y-x ∉ U)
    (hu : u ≤ t) (z : ℕ) :
    den t * hits {i | sample g A i + z ∈ X} (prior (t+1)) ≤
      den t * prior t + num t * lengthAt t := by
  let e := sample g A
  let I := (Ico (prior t) (prior (t+1))).filter (fun i => e i + z ∈ X)
  have he := sample_mono ha g
  have h1 {x : ℕ} (h : x ∈ I.image e) : x ∈ block g A t ∧ x+z ∈ X ∧ u ≤ x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hl,hh⟩ := mem_Ico.mp (mem_filter.mp hi).1
    have hc := inside_block ha g i
    rw [clock_eq hl hh] at hc
    exact ⟨hc,(mem_filter.mp hi).2,le_trans hu
      (le_trans (prior_strict.id_le _) (le_trans hl (he.id_le i)))⟩
  have h2 : Erase.independent (↑(label t)) (I.image e) := by
    intro x h y h' hxy hd
    have hl := (h1 h).2.2
    have hh := (h1 h').2.2
    have hb : y-x ≤ (label t).sup id := le_sup (f := id) (show y-x ∈ label t from hd)
    apply hx (x+z) (h1 h).2.1 (y+z) (h1 h').2.1 (by omega) (by omega) (by omega) (by omega)
    rw [Nat.add_sub_add_right]
    exact hf hd
  have h3 := batch_cap (u := gate g A t) ha hv (I.image e) (fun _ h => (h1 h).1) h2
  change den t * (I.image e).card ≤ num t * (block g A t).card at h3
  rw [card_image_of_injective _ he.injective,(block_spec ha g t).2.1] at h3
  have h4 : hits {i | e i + z ∈ X} (prior t) ≤ prior t :=
    le_trans (card_filter_le _ _) (card_range _).le
  rw [hits_split _ (prior_strict.monotone (Nat.le_succ t)),Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h4) h3

theorem squeeze {m l v : ℕ} (ht : 2*c*q ≤ t)
    (hl : (t+1)*(m+1) ≤ l) (hh : (c*p+1)*(m+l) ≤ c*q*v)
    (hm : 2*c*q*v ≤ 2*c*q*m + (2*c*p+1)*l) : False := by
  have : 2*c*q*m < l := lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_right m ht)
    (by rw [Nat.succ_mul,Nat.mul_succ]; omega)) hl
  nlinarith only [this,hh,hm,Nat.zero_le (c*p*m),Nat.zero_le m]

theorem force (ha : cofinal A) (g : ℕ → ℕ) (hr : atMost A U p q)
    (hx : shifted (sample g A) p q X) : ¬avoids X U := by
  intro hn
  obtain ⟨c,hc,N,hN⟩ := hx
  obtain ⟨k,hk,F,hF,hv⟩ := extract_cap (hr (2*c) (by omega))
  obtain ⟨u,hcut⟩ := cutoff hn (F.sup id)
  obtain ⟨t,ht,he,ha',hb',hm⟩ := schedule hk (2*c*p+1) (2*c*q) F (u+2*c*q+N)
  have hreq : supply A (size t) (num t) (den t) (label t) := by
    rw [he,ha',hb',hm]
    exact hv
  rw [← hm] at hF hcut
  obtain ⟨z,h2⟩ := hN (prior (t+1)) (le_trans (by omega : N ≤ t+1) (prior_strict.id_le _))
  have h1 := finite_block ha g hreq hF hcut (by omega) z
  rw [ha',hb'] at h1
  rw [prior_succ] at h2 h1
  exact squeeze (t := t) (by omega) (Nat.le_mul_of_pos_right _ (he.symm ▸ hk)) h2 h1

end Erdos332.Quota.Hall
