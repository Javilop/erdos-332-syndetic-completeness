import PowerNormal

/-! No rounding in the target. For every input the *integer* optimum
appears as an exact asymptotic minimum of a diagonal binary form. -/
noncomputable section
namespace Erdos332.Power
open Set Staircase
open scoped Classical
set_option autoImplicit false

def arbitrarilyNear (k : ℕ) (u : ℝ) (C : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ m n : ℕ, N ≤ m ∧ N ≤ n ∧
    |(u*n)^k - (m:ℝ)^k| < C + ε

def lowerCut (k : ℕ) (u : ℝ) (C : ℕ) : Prop :=
  ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → (C:ℝ) < |(u*n)^k - (m:ℝ)^k|

variable {k C : ℕ} {d : ℕ → ℕ}

theorem near_label (hk : 3 ≤ k) (hd : admissible d) (hr : returns d C)
    (ε : ℝ) (he : 0 < ε) (N : ℕ) :
    ∃ m n : ℕ, N ≤ m ∧ N ≤ n ∧
    C < (beta k d*n)^k - (m:ℝ)^k ∧ (beta k d*n)^k - (m:ℝ)^k < C + ε := by
  obtain ⟨B,hB⟩ := exists_nat_gt ε⁻¹
  obtain ⟨i,hi,e⟩ := hr (B+N)
  have he' : 1 < ε * (i+1 : ℝ) := by
    rw [mul_comm]
    exact (inv_lt_iff_one_lt_mul₀ he).mp
      (hB.trans_le (by exact_mod_cast (show B ≤ i+1 by omega)))
  obtain ⟨h₁,h₂⟩ := estimate hk hd i
  have hh : err k d i < ε :=
    (mul_lt_mul_iff_left₀ (by positivity : 0 < (i+1:ℝ))).mp (h₂.trans he')
  have hN := (show N ≤ i+1 by omega).trans (state_big hk hd i)
  unfold err at h₁ hh
  rw [e] at h₁ hh
  exact ⟨_,_,hN.trans (state_good hk hd i).lo,hN,by linarith only [h₁],by linarith only [hh]⟩

private lemma eventually_large (h : ∀ a < C, ¬ returns d a) : ∃ I, ∀ i ≥ I, C ≤ d i := by
  have t : ∀ a ∈ Iio C, ∃ N : ℕ, ∀ i ≥ N, d i ≠ a := by
    intro a ha
    by_contra! hh
    exact h a ha hh
  choose! N hN using t
  obtain ⟨I,hI⟩ := ((finite_Iio C).image N).bddAbove
  refine ⟨I,fun i hi => le_of_not_gt fun hh => ?_⟩
  exact hN _ hh i ((hI ⟨_,hh,rfl⟩).trans hi) rfl

theorem lower_of_no_smaller (hk : 3 ≤ k) (hd : admissible d)
    (h : ∀ a < C, ¬ returns d a) : lowerCut k (beta k d) C := by
  obtain ⟨I,hI⟩ := eventually_large h
  obtain ⟨N,hN⟩ := (encoded hk hd).2 (C+1) I
  refine ⟨N+1,fun m n hm hn => ?_⟩
  let u := beta k d
  let F := ⌊(u*n)^k⌋₊
  have h0 := one_beta hk hd
  have ho : 1 ≤ u := h0
  have flo : (F:ℝ) ≤ (u*n)^k := Nat.floor_le (pow_nonneg (mul_nonneg (by linarith : 0 ≤ u) (Nat.cast_nonneg _)) k)
  have fhi : (u*n)^k < (F:ℝ)+1 := Nat.lt_floor_add_one _
  have fne : (u*n)^k ≠ (F:ℝ) := non_integral hk hd n (by omega) F
  have flo' := lt_of_le_of_ne flo fne.symm
  change (C:ℝ) < |(u*n)^k - (m:ℝ)^k|
  by_contra! H
  rw [abs_le] at H
  have l : F ≤ m^k + C := by
    exact_mod_cast (show (F:ℝ) ≤ (m:ℝ)^k+C by linarith only [flo,H.2])
  have r : m^k ≤ F + (C+1) := by
    exact_mod_cast (show (m:ℝ)^k ≤ (F:ℝ)+(C+1) by linarith only [fhi,H.1])
  obtain ⟨j,hj,t,ht,e⟩ := hN m n (by omega) (by omega)
    (show ((F:ℤ)-(↑(m^k : ℕ):ℤ)).natAbs ≤ C+1 by omega)
  change F = m^k+t^k*d j at e
  have ha := (hI j hj).trans (Nat.le_mul_of_pos_left (d j) (by positivity : 0 < t^k))
  have hs : (m:ℝ)^k+C ≤ (F:ℝ) := by exact_mod_cast (show m^k+C ≤ F by omega)
  linarith only [hs,flo',H.2]

theorem near_iff (hk : 3 ≤ k) (hd : admissible d) (C : ℕ) :
    arbitrarilyNear k (beta k d) C ↔ ∃ a ≤ C, returns d a := by
  constructor
  · intro hn
    by_contra! h
    obtain ⟨N,hN⟩ := lower_of_no_smaller (C := C+1) hk hd (fun a ha => h a (by omega))
    obtain ⟨m,n,hm,hl,he⟩ := hn 1 (by norm_num) N
    exact (not_lt_of_ge (hN m n hm hl).le) (by simpa using he)
  · rintro ⟨a,ha,hr⟩ ε he N
    obtain ⟨m,n,hm,hn,lo,hi⟩ := near_label hk hd hr ε he N
    have hu : (a:ℝ) ≤ C := by exact_mod_cast ha
    rw [← abs_of_nonneg (show 0 ≤ (beta k d*n)^k-(m:ℝ)^k from (Nat.cast_nonneg _).trans lo.le)] at hi
    exact ⟨m,n,hm,hn,hi.trans_le (by linarith only [hu])⟩

end Erdos332.Power

namespace Erdos332.Normal
open Set Staircase
set_option autoImplicit false
variable {k C : ℕ} {g : ℕ → ℕ}

lemma label_cut (hg : Grows g) (a : Tape) {u : ℕ} (h : Power.returns (labels g a) u) :
    Bound (ones a) u := by
  cases u with
  | zero =>
    obtain ⟨i,_,he⟩ := h 0
    have := (admissible g a i).1
    omega
  | succ m => exact (label_iff hg a m).mp h

theorem form_iff (hk : 3 ≤ k) (hg : Grows g) (a : Tape) (C : ℕ) :
    Power.arbitrarilyNear k (coefficient k g a) C ↔ Bound (ones a) C := by
  unfold coefficient
  rw [Power.near_iff hk (admissible g a)]
  constructor
  · rintro ⟨u,hu,hr⟩
    exact bound_mono (label_cut hg a hr) hu
  · intro h
    cases C with
    | zero => exact (Nat.not_lt_zero _ h.1).elim
    | succ m => exact ⟨_,le_rfl,(label_iff hg a m).mpr h⟩

theorem exact_minimum (hk : 3 ≤ k) (hg : Grows g) (a : Tape)
    (h : Bound (ones a) C) (hmin : ∀ c < C, ¬Bound (ones a) c) :
    Power.lowerCut k (coefficient k g a) C ∧
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ m n : ℕ, N ≤ m ∧ N ≤ n ∧
      C < (coefficient k g a*n)^k - (m:ℝ)^k ∧
      (coefficient k g a*n)^k - (m:ℝ)^k < C + ε := by
  refine ⟨Power.lower_of_no_smaller hk (admissible g a) (fun u hu hr =>
    hmin u hu (label_cut hg a hr)), Power.near_label hk (admissible g a) ?_⟩
  cases C with
  | zero => exact (Nat.not_lt_zero _ h.1).elim
  | succ m => exact (label_iff hg a m).mpr h

theorem escape (hk : 3 ≤ k) (hg : Grows g) (a : Tape)
    (h : ¬ HasBoundedGaps (D_A (ones a))) (B : ℕ) :
    Power.lowerCut k (coefficient k g a) B :=
  Power.lower_of_no_smaller hk (admissible g a)
    (fun u _ hr => h ⟨u,label_cut hg a hr⟩)

end Erdos332.Normal
