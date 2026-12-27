import PowerRounding

/-! No unrelated rational approximants can create spurious bounded
differences. The determinant estimates here do not require a continued
fraction library or any classification of best approximations. -/
noncomputable section
namespace Erdos332.Power
open Set
open Node

lemma close_powers {x y n B : ℝ} (hx : 0 ≤ x) (hn : 1 ≤ n) (hy : n ≤ y)
    {k : ℕ} (hk : 3 ≤ k) (h₁ : y^k-x^k ≤ B) (h₂ : x^k-y^k ≤ B) :
    (y-x)*n^2 ≤ B ∧ (x-y)*n^2 ≤ B := by
  have hn0 : 0 ≤ n := by linarith
  have hy0 := hn0.trans hy
  have H := (pow_le_pow_left₀ hn0 hy 2).trans
    (pow_le_pow_right₀ (hn.trans hy) (show 2 ≤ k-1 by omega))
  have a : x * x^(k-1) = x^k := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have b : y * y^(k-1) = y^k := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have b0 : 0 ≤ B := by linarith
  rcases le_total x y with h|h
  · have l := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h (k-1)) hx
    have m := mul_le_mul_of_nonneg_left H (sub_nonneg.mpr h)
    exact ⟨by linarith only [a,b,l,m,h₁],
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg _)).trans b0⟩
  · have l := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy0 h (k-1)) hx
    have m := mul_le_mul_of_nonneg_left H (sub_nonneg.mpr h)
    exact ⟨(mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg _)).trans b0,
      by linarith only [a,b,l,m,h₂]⟩

lemma scaled_error {e q n B : ℝ} (h : e*n^2 ≤ B) (hB : 6*B < n)
    (hn : 0 < n) (hq : 0 < q) (hl : q ≤ 3*n) : 2*e*q < 1 := by
  rcases le_or_gt e 0 with he|he
  · nlinarith only [mul_nonpos_of_nonpos_of_nonneg he hq.le]
  · apply (mul_lt_mul_iff_left₀ hn).mp
    have H := mul_le_mul_of_nonneg_left hl (mul_nonneg he.le hn.le)
    nlinarith only [H,h,hB]

variable {r : Node} {k i a m n B : ℕ} {d : ℕ → ℕ} {β : ℝ}

lemma root_control (hk : 3 ≤ k) (hb : 1 ≤ β)
    (hB : 6*(B+1) < n) (hq : 0 < r.q) (hl : r.q ≤ 3*n)
    (h : ((⌊(β*n)^k⌋₊:ℤ) - ↑(m^k : ℕ)).natAbs ≤ B) :
    2*(β*n-m)*r.q < 1 ∧ 2*((m:ℝ)-β*n)*r.q < 1 := by
  have nh : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have byn : (n:ℝ) ≤ β*n := le_mul_of_one_le_left (Nat.cast_nonneg n) hb
  have h0 := Nat.floor_le (pow_nonneg ((Nat.cast_nonneg n).trans byn) k)
  have h1 := Nat.lt_floor_add_one ((β*n)^k)
  have l : (⌊(β*n)^k⌋₊:ℝ) ≤ (m:ℝ)^k+B := by
    exact_mod_cast (show ⌊(β*n)^k⌋₊ ≤ m^k+B by omega)
  have u : (m:ℝ)^k ≤ (⌊(β*n)^k⌋₊:ℝ)+B := by
    exact_mod_cast (show m^k ≤ ⌊(β*n)^k⌋₊+B by omega)
  obtain ⟨e,f⟩ := close_powers (Nat.cast_nonneg m) nh byn hk (B := (B:ℝ)+1)
    (by linarith only [h1,l]) (by linarith only [h0,u])
  have s : 6*((B:ℝ)+1) < n := by exact_mod_cast hB
  have q : (0:ℝ) < r.q := by exact_mod_cast hq
  have v : (r.q:ℝ) ≤ 3*n := by exact_mod_cast hl
  have nn : (0:ℝ) < n := by linarith
  exact ⟨scaled_error e s nn q v,scaled_error f s nn q v⟩

lemma scale_exists (hk : 3 ≤ k) (hd : admissible d) (I : ℕ)
    (hn : (state k d I).q ≤ n) :
    ∃ i ≥ I, (state k d i).q ≤ 3*n ∧ 2*n ≤ (state k d (i+1)).v := by
  let j := Nat.findGreatest (fun j => (state k d j).q ≤ n) n
  have IN : I ≤ n := le_trans (Nat.le_succ I) ((state_big hk hd I).trans hn)
  have hj : (state k d j).q ≤ n := Nat.findGreatest_spec (P := fun l => (state k d l).q ≤ n) IN hn
  have ij : I ≤ j := le_of_not_gt fun h => (Nat.findGreatest_is_greatest h IN) hn
  have bound : n < (state k d (j+1)).q := by
    by_contra! h
    exact (Nat.findGreatest_is_greatest (show j < j+1 by omega)
      (by have := state_big hk hd (j+1); omega)) h
  have aux (l : ℕ) : 2*(state k d (l+1)).q ≤ 3*(state k d (l+1)).v ∧
      2*(state k d l).q ≤ (state k d (l+1)).v := by
    have H := cost (state_good hk hd l) (hd l) hk
    have := H.fast
    have := (next_eq H).2
    rw [state]
    omega
  by_cases h : 3*n ≤ (state k d (j+1)).q
  · have := (aux j).1
    exact ⟨j,ij,by omega,by omega⟩
  · have := (aux (j+1)).2
    exact ⟨j+1,by omega,by omega,by omega⟩

lemma determinant_zero (hk : 3 ≤ k) (hd : admissible d) (hB : 6*(B+1) < n)
    (h : ((⌊(beta k d*n)^k⌋₊:ℤ) - ↑(m^k : ℕ)).natAbs ≤ B)
    (hl : (state k d i).q ≤ 3*n) (hu : 2*n ≤ (state k d (i+1)).v) :
    m * (state k d i).q = n * (state k d i).p := by
  let r := state k d i
  have hg := state_good hk hd i
  obtain ⟨e,f⟩ := root_control hk (one_beta hk hd) hB hg.pos hl h
  have hq : (0:ℝ) < r.q := by exact_mod_cast hg.pos
  have hβ : (r.p:ℝ) ≤ beta k d*r.q := (div_le_iff₀ hq).mp (contained hk hd i).1
  have le : 2*(n:ℝ) ≤ (state k d (i+1)).v := by exact_mod_cast hu
  have a := (discrepancy hg (cost hg (hd i) hk) (β := beta k d) (contained hk hd (i+1))).2
  change (beta k d * r.q - r.p) * (state k d (i+1)).v ≤ 1 at a
  have z := (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hβ)).trans a
  have w := mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg n)
  have L : (m:ℝ)*r.q < n*(r.p:ℝ)+1 := by unfold r at *; linarith only [f,z]
  have U : (n:ℝ)*r.p < m*(r.q:ℝ)+1 := by unfold r at *; linarith only [e,w]
  have L' : m*r.q < n*r.p+1 := by exact_mod_cast L
  have U' : n*r.p < m*r.q+1 := by exact_mod_cast U
  change m*r.q = n*r.p
  omega

lemma is_multiple (h : r.Good k i) (e : m*r.q = n*r.p) (hn : 0 < n) :
    ∃ t : ℕ, 1 ≤ t ∧ m = r.p*t ∧ n = r.q*t := by
  have E : r.q*(r.u*n) = r.q*(r.v*m)+n := by
    nlinarith only [congrArg (fun x => r.v*x) e, congrArg (fun x => n*x) h.det]
  have dvd : r.q ∣ n := (Nat.dvd_add_iff_right (dvd_mul_right r.q (r.v*m))).mpr
    ⟨r.u*n,E.symm⟩
  obtain ⟨t,ht⟩ := dvd
  have tp : 1 ≤ t := Nat.pos_of_ne_zero (by intro eq; rw [eq,mul_zero] at ht; omega)
  refine ⟨t,tp,?_,ht⟩
  apply Nat.eq_of_mul_eq_mul_right h.pos
  rw [e, ht]
  ring

lemma mult_bound (hk : 3 ≤ k) (hd : admissible d) (i t : ℕ)
    (h : ((⌊(beta k d * (↑((state k d i).q*t) : ℝ)) ^ k⌋₊:ℤ) -
      ↑(((state k d i).p*t)^k : ℕ)).natAbs ≤ B) : t^k ≤ B := by
  let r := state k d i
  have H := (estimate hk hd i).1
  unfold err at H
  have low : (r.p*t)^k + t^k * d i ≤ ⌊(beta k d * (↑(r.q*t) : ℝ)) ^ k⌋₊ := by
    apply Nat.le_floor
    push_cast
    rw [← mul_assoc, mul_pow, mul_pow]
    unfold r
    linarith only [mul_nonneg H.le (pow_nonneg (Nat.cast_nonneg (α := ℝ) t) k)]
  have he : t^k ≤ t^k*d i := by simpa using Nat.mul_le_mul_left (t^k) (hd i).1
  unfold r at low
  omega

theorem encoded (hk : 3 ≤ k) (hd : admissible d) : crossSpec k (beta k d) d := by
  refine ⟨fun _ h => many hk hd h, ?_⟩
  intro B I
  refine ⟨(state k d (I+B)).q + 6*(B+1)+1, ?_⟩
  intro m n _ hn h
  obtain ⟨j,hj,h1,h2⟩ := scale_exists hk hd (I+B) (n:=n) (by omega)
  have he := determinant_zero hk hd (by omega : 6*(B+1)<n) h h1 h2
  obtain ⟨t,ht,rfl,rfl⟩ := is_multiple (state_good hk hd j) he (by omega)
  exact ⟨j,by omega,t,ht,rounded hk hd j t ht ((mult_bound hk hd j t h).trans (by omega))⟩

end Erdos332.Power
