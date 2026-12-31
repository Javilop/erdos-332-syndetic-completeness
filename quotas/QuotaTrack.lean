import QuotaSelect

/-! No consistency assumption on optimal finite selections. -/
namespace Erdos332.Quota
open Finset
open scoped Classical
set_option autoImplicit false

variable {e r : ℕ → ℕ} {T : Set ℕ} {b : ℕ → Finset ℕ}
variable {I : Finset ℕ} {v : ℕ}

theorem one_block (h : optimum e r T b) (t : ℕ) (hv : r t ≤ v) (hf : free e T v I)
    (B : Set ℕ) (hB : ∀ i, i ∈ B → i ∈ I) :
    ((cell r t).filter (· ∈ B)).card ≤ ((cell r t).filter (· ∈ marked b)).card := by
  apply le_trans ((h t).2.2 _ (filter_subset (· ∈ B) (cell r t)) ?_)
  · apply card_le_card
    exact fun i hi => mem_filter.mpr ⟨(h t).1 hi, t,hi⟩
  intro i hi j hj hij hle
  exact hf i (hB i (mem_filter.mp hi).2) j (hB j (mem_filter.mp hj).2)
    hij (le_trans hle hv)

theorem at_edge (h : optimum e r T b) (hr : Monotone r) (ht : ∀ t, r t ≤ t)
    (hf : free e T v I) (B : Set ℕ) (hB : ∀ i, i ∈ B → i ∈ I)
    (t : ℕ) (hv : r t ≤ v) :
    hits B (t^3) ≤ hits (marked b) (t^3) + t*t := by
  induction t with
  | zero => simp [hits]
  | succ t ih =>
    have hv' := le_trans (hr (Nat.le_succ t)) hv
    have hc := one_block h t hv' hf B hB
    have hu := ht t
    have h1 := ih hv'
    have h2 := hits_loss B (show t^3 ≤ t^3 + r t by omega)
    have h3 := hits_mono (marked b) (show t^3 ≤ t^3 + r t by omega)
    have h4 : t^3 + r t ≤ (t+1)^3 := by nlinarith
    have h5 := hits_split B h4
    have h6 := hits_split (marked b) h4
    unfold cell at hc
    rw [Nat.add_sub_cancel_left] at h2
    nlinarith only [h1,h2,h3,h5,h6,hu,hc]

theorem track (h : optimum e r T b) (hr : Monotone r) (ht : ∀ t, r t ≤ t)
    {t n : ℕ} (htn : t^3 ≤ n) (hnt : n < (t+1)^3)
    (hI : I ⊆ range n) (hf : free e T (r t) I) :
    I.card ≤ hits (marked b) n + (4*t*t+3*t+1) := by
  have he := at_edge h hr ht hf (I : Set ℕ) (fun _ x => x) t le_rfl
  have hl := hits_loss (I : Set ℕ) htn
  rw [hits_full hI _ (fun _ => Iff.rfl)] at hl
  have hm := hits_mono (marked b) htn
  have hn := Nat.sub_add_cancel htn
  nlinarith only [he,hl,hm,hn,hnt]

theorem small_error {k t n : ℕ} (hk : 0 < k) (ht : 16*k ≤ t) (hn : t^3 ≤ n) :
    2*k*(4*t*t+3*t+1) ≤ n := by
  have ht1 : 1 ≤ t := by omega
  have h1 : 4*t*t+3*t+1 ≤ 8*(t*t) := by nlinarith
  calc
    _ ≤ 2*k*(8*(t*t)) := Nat.mul_le_mul_left _ h1
    _ = 16*k*(t*t) := by ring
    _ ≤ t*(t*t) := Nat.mul_le_mul_right _ ht
    _ = t^3 := by ring
    _ ≤ _ := hn

theorem shrink {p q n u w d : ℕ} (hq : 2*p ≤ q)
    (h : q*u ≤ q*w + n) {z : ℕ} (hz : w ≤ z+d) (hd : 2*p*d ≤ n) :
    p*u ≤ p*z+n := by
  have h1 : 2*p*u ≤ 2*p*w+n := by
    rcases le_total u w with hle | hle
    · exact le_trans (Nat.mul_le_mul_left _ hle) (Nat.le_add_right _ _)
    have hi := Nat.mul_le_mul_left (q-2*p) hle
    rw [Nat.sub_mul,Nat.sub_mul] at hi
    have hl := Nat.mul_le_mul_right w hq
    have hu := Nat.mul_le_mul_right u hq
    omega
  have h2 := Nat.mul_le_mul_left (2*p) hz
  nlinarith only [hd,h1,h2]

theorem realize {L : ℕ → ℕ} (he : StrictMono e) (hp : positive T) (h : fits e L T) :
    ∃ A : Set ℕ, A ⊆ Set.range e ∧ meets e L A ∧ avoids A T := by
  obtain ⟨r,hr,ht,hu,hs⟩ := schedule h
  obtain ⟨b,hb⟩ := choose_marks e r T
  refine ⟨e '' marked b,Set.image_subset_range _ _,?_,no_tail hb he hp hr hu⟩
  intro k hk
  obtain ⟨K,hK⟩ := hu (2*k)
  refine ⟨(K+16*k)^3,fun n hn => ?_⟩
  obtain ⟨t,hlo,hhi⟩ := cube n
  have htK : K+16*k ≤ t := by
    by_contra hl
    have := Nat.pow_le_pow_left (show t+1 ≤ K+16*k by omega) 3
    omega
  obtain ⟨I,hI,hf,hc⟩ := hs t n hlo
  rw [pullback he]
  exact shrink (le_trans hK (hr (by omega : K ≤ t))) hc
    (track hb hr ht hlo hhi hI hf) (small_error hk (by omega) hlo)

end Erdos332.Quota
