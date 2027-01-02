import Criterion
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! How far can a quadratic track move across a deleted run? -/
namespace Erdos332.Rays
set_option autoImplicit false

theorem slow {δ h m e s t : ℝ} (hd : 0 ≤ δ) (hm : 0 < m)
    (he : 0 ≤ e)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ h*m)
    (hj : t-s ≤ e) (hclose : δ*m^2 ≤ 4) (hcost : 32*h*e ≤ m) :
    δ*t^2 ≤ δ*s^2 + 1/4 := by
  have a : (t-s)*(t+s) ≤ e*(2*h*m) :=
    mul_le_mul hj (by linarith) (by linarith) he
  have b : e*(2*h*m) ≤ m^2/16 := by
    linarith only [mul_le_mul_of_nonneg_right hcost hm.le]
  have c := mul_le_mul_of_nonneg_left (a.trans b) hd
  linarith only [c,hclose]

theorem late {δ h m s : ℝ} (hd : 0 ≤ δ)
    (hs : 0 ≤ s) (hclose : δ*m^2 ≤ 4) (hcost : 32*h ≤ m)
    (hval : 1/2 ≤ δ*s^2) : h ≤ s := by
  by_contra! h
  have hb : (32*s)^2 ≤ m^2 := by
    apply pow_le_pow_left₀ (by linarith) (by linarith)
  have hc := mul_le_mul_of_nonneg_left hb hd
  linarith only [hc,hclose,hval]

theorem survives {δ : ℝ} {h m j : ℕ} (hj : j < h)
    (E : Finset ℕ) (hsize : 32*h*(E.card+1) ≤ m)
    (hlo : 1 ≤ δ*(m:ℝ)^2) (hhi : δ*(m:ℝ)^2 ≤ 4) :
    ∃ t : ℕ, h ≤ t ∧ t ≤ h*m ∧ t ∉ E ∧
      (j:ℝ) < δ*(t:ℝ)^2 ∧ δ*(t:ℝ)^2 < (j:ℝ)+1 := by
  classical
  have hh : 0 < h := by omega
  have hb : 32*h ≤ m := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hsize
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hd : 0 ≤ δ := by
    by_contra! hn
    linarith only [hlo,mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg (m:ℝ))]
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hj1 : (j:ℝ)+1 ≤ h := by exact_mod_cast hj
  have last : (j:ℝ)+1 ≤ δ*((↑(h*m) : ℝ))^2 := by
    push_cast
    rw [mul_pow, mul_left_comm]
    nlinarith only [hh1,hj1,mul_le_mul_of_nonneg_left hlo (sq_nonneg (h:ℝ))]
  have hit : ∃ t : ℕ, (j:ℝ)+1/2 ≤ δ*(t:ℝ)^2 :=
    ⟨h*m,by linarith only [last]⟩
  let k := Nat.find hit
  have hk : (j:ℝ)+1/2 ≤ δ*(k:ℝ)^2 := Nat.find_spec hit
  have hk0 : h ≤ k := by
    have r := late (s := (k:ℝ)) (h := (h:ℝ)) hd (by positivity)
      hhi (by exact_mod_cast hb) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    exact_mod_cast r
  have hk1 : k ≤ h*m := Nat.find_min' hit (show (j:ℝ)+1/2 ≤ δ*((↑(h*m) : ℝ))^2 by linarith only [last])
  let s := k-1
  have hs : s < k := by unfold s; omega
  have low : δ*(s:ℝ)^2 < (j:ℝ)+1/2 := lt_of_not_ge (Nat.find_min hit hs)
  have bound : ∀ t : ℕ, s ≤ t → t ≤ h*m → t ≤ s+(E.card+1) →
      δ*(t:ℝ)^2 < (j:ℝ)+1 := by
    intro t hst ht hjt
    have hx : (t:ℝ) ≤ (s:ℝ) + (E.card+1:ℝ) := by exact_mod_cast hjt
    have u := slow (h := (h:ℝ)) (t := (t:ℝ)) (s := (s:ℝ)) (e := E.card+1)
      hd hm (by positivity) (by positivity) (by exact_mod_cast hst)
      (by exact_mod_cast ht) (by linarith only [hx]) hhi (by exact_mod_cast hsize)
    linarith only [u,low]
  have room : s+(E.card+1) ≤ h*m := by
    by_contra! bad
    exact (not_lt.mpr last) (bound _ (by omega) le_rfl bad.le)
  obtain ⟨t,htt,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show E.card < (Finset.Ioc s (s+(E.card+1))).card by rw [Nat.card_Ioc]; omega)
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp htt
  have hkt : k ≤ t := by unfold s at hl; omega
  have hu' := hu.trans room
  have grow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k)
    (show (k:ℝ) ≤ t by exact_mod_cast hkt) 2) hd
  exact ⟨t,hk0.trans hkt,hu',hout,by linarith only [hk,grow],bound _ hl.le hu' hu⟩

end Erdos332.Rays
