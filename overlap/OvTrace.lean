import OvCost
import OvStack

/-! A trace budget suffices. The rows need no individual bound in the certificate. -/
namespace Erdos332.Overlap
open Finset
noncomputable section
set_option autoImplicit false

def paid (A : Set ℕ) (b : ℝ) (H : ℕ) : Prop :=
  ∃ (m : ℕ) (u v : Row), frame A H m u v ∧
    (∑ i ∈ range H, en m (u i)) ≤ H*b

def test (A : Set ℕ) (b : ℝ) : Prop := ∀ H, 0 < H → paid A b H

theorem test_of_passes {A : Set ℕ} {b : ℝ} (h : passes A b) : test A b := by
  intro H hH
  obtain ⟨m,u,v,hf,hb⟩ := h H hH
  refine ⟨m,u,v,hf,?_⟩
  have hh : ∀ i ∈ range H, en m (u i) ≤ b := fun i hi => hb i (mem_range.mp hi)
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum hh

theorem frame.blend {A : Set ℕ} {H m k h : ℕ} {u v : Row} (hf : frame A H m u v)
    (hk : 0 < k) (hle : k+h ≤ H) :
    frame A h (k*m) (Overlap.blend m k u) (Overlap.blend m k v) := by
  obtain ⟨hr,F,hs,r,t,hr₀,ht₀,hc⟩ := hf
  refine ⟨blend_rich hr hk hle,F,fun z hz => ⟨(hs z hz).1,by have := (hs z hz).2;omega⟩,
    r,t,hr₀,ht₀,?_⟩
  intro i j hij hj
  rw [blend_dot,blend_dot,← sub_div,← sum_sub_distrib]
  let w := if i=j then t else r*(hits F (j-i) : ℝ)
  have he : ∀ z ∈ range k, dot m (u (z+i)) (u (z+j)) - dot m (v (z+i)) (v (z+j)) = w := by
    intro z hz
    have := mem_range.mp hz
    simpa [w,show z+j-(z+i)=j-i by omega] using hc (z+i) (z+j) (by omega) (by omega)
  rw [sum_congr rfl he, sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀]
  exact_mod_cast hk.ne'

theorem shifted_sum {k h : ℕ} (f : ℕ → ℝ) (hn : ∀ i, 0 ≤ f i) {i : ℕ} (hi : i < h) :
    (∑ t ∈ range k, f (t+i)) ≤ ∑ t ∈ range (k+h), f t := by
  calc
    _ ≤ ∑ t ∈ range (i+k), f t := by
      rw [sum_range_add]
      simp only [add_comm i]
      exact le_add_of_nonneg_left (sum_nonneg (fun _ _ => hn _))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => hn _)

theorem spread {A : Set ℕ} {b c : ℝ} (h : test A b) (hbc : b < c) : passes A c := by
  intro H _
  obtain ⟨n,hn⟩ := exists_nat_gt ((H:ℝ)*b/(c-b))
  let k := n+1
  have h₀ : 0 < k := Nat.succ_pos _
  have hx : (H:ℝ)*b < k*(c-b) := by
    rw [← div_lt_iff₀ (sub_pos.mpr hbc)]
    exact hn.trans (by exact_mod_cast Nat.lt_succ_self n)
  obtain ⟨m,u,v,hf,ht⟩ := h (k+H) (by omega)
  refine ⟨k*m,blend m k u,blend m k v,hf.blend h₀ le_rfl,?_⟩
  intro i hi
  rw [en,blend_dot]
  apply (div_le_iff₀ (by positivity : 0 < (k:ℝ))).mpr
  have hv := shifted_sum (k:=k) (fun t => en m (u t)) (fun _ => en_nonneg _ _) hi
  refine le_trans (hv.trans ht) ?_
  rw [Nat.cast_add]
  linarith only [hx]

theorem valid {A : Set ℕ} {b : ℝ} (h : test A b) : HasBoundedGaps (D_A A) :=
  sound (spread h (show b < b+1 by linarith))

end
end Erdos332.Overlap
