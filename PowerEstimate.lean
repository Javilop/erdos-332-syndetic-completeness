import PowerInterval

/-! Elementary power estimates and the rounding error. -/
noncomputable section
namespace Erdos332.Power
open Set

lemma tangent {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) {k : ℕ} (hk : k ≠ 0) :
    k * x^(k-1) * (y-x) ≤ y^k-x^k ∧ y^k-x^k ≤ k * y^(k-1) * (y-x) := by
  have hy := hx.trans h
  have he := sub_nonneg.mpr h
  cases k with
  | zero => contradiction
  | succ k =>
    clear hk
    simp only [Nat.succ_sub_one]
    induction k with
    | zero => simp
    | succ k ih =>
      have l := mul_le_mul_of_nonneg_left ih.1 hx
      have u := mul_le_mul_of_nonneg_left ih.2 hy
      have mid := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h (k+1)) he
      simp only [pow_succ, Nat.cast_succ] at l u mid ⊢
      constructor
      · nlinarith only [l,mid]
      · nlinarith only [u,mid]

lemma tangent_upper {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) {k : ℕ} (hk : 3 ≤ k) :
    (1-k*(y-x))*(y^k-x^k) ≤ k*x^(k-1)*(y-x) := by
  have hy := hx.trans h
  have hx0 : 0 ≤ x := by linarith
  have hy0 := hx0.trans h
  have E : y^(k-1) - x^(k-1) ≤ y^k - x^k := by
    have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 h (k-1)) (sub_nonneg.mpr hx)
    have hv := mul_le_mul_of_nonneg_right h (pow_nonneg hy0 (k-1))
    have ek : k-1+1 = k := by omega
    conv_rhs => rw [← ek, pow_succ, pow_succ]
    nlinarith only [hu,hv]
  have H := mul_le_mul_of_nonneg_right E
     (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr h))
  nlinarith only [H,(tangent hx0 h (show k ≠ 0 by omega)).2]

/-- Multiplication by the upper denominator leaves only one error term. -/
lemma trap {x y d a b : ℝ} (hx : 1 ≤ x) (h : x ≤ y) {k : ℕ} (hk : 3 ≤ k)
    (low : 1 ≤ (y-x)*a) (high : (y-x)*b ≤ 1) (ha : 0 < a) (hb : 0 < b)
    (hcost : a*d < k*x^(k-1)) :
    d < y^k - x^k ∧ (y^k - x^k)*(b-k) ≤ k*x^(k-1) := by
  have hx0 : 0 ≤ x := by linarith
  have u := sub_nonneg.mpr (pow_le_pow_left₀ hx0 h k)
  have hc : 0 ≤ k*x^(k-1) := by positivity
  constructor
  · apply (mul_lt_mul_iff_left₀ ha).mp
    have L := (tangent hx0 h (show k ≠ 0 by omega)).1
    nlinarith only [hcost,mul_le_mul_of_nonneg_right L ha.le,mul_le_mul_of_nonneg_left low hc]
  · have H := tangent_upper hx h hk
    have a1 := mul_le_mul_of_nonneg_right H hb.le
    have a2 := mul_le_mul_of_nonneg_left high (show 0 ≤ k*(y^k-x^k)+k*x^(k-1) by positivity)
    linarith only [a1,a2]

lemma small_error {e q d z u : ℝ} (he : 0 < e) (hq : 0 < q)
    (hd : 0 < d) (hu : d ≤ u) (hs : 64*u^3 ≤ q)
    (h1 : e*z ≤ 5*q*d) (h2 : q^2 ≤ z*d) : e*u < 1 := by
  have hu0 := hd.trans_le hu
  have H : e*q^2 ≤ 5*q*d^2 := by
    calc
      _ ≤ e*(z*d) := mul_le_mul_of_nonneg_left h2 he.le
      _ = (e*z)*d := by ring
      _ ≤ (5*q*d)*d := mul_le_mul_of_nonneg_right h1 hd.le
      _ = _ := by ring
  have H' : 5*u^3 < q := by nlinarith only [hs,pow_pos hu0 3]
  apply (mul_lt_mul_iff_left₀ (pow_pos hq 2)).mp
  calc
    _ = (e*q^2)*u := by ring
    _ ≤ 5*q*d^2*u := mul_le_mul_of_nonneg_right H hu0.le
    _ ≤ 5*q*u^2*u := by gcongr
    _ < 1*q^2 := by nlinarith only [mul_lt_mul_of_pos_right H' hq]

open Node
variable {k : ℕ} {d : ℕ → ℕ}

def err (k : ℕ) (d : ℕ → ℕ) (i : ℕ) : ℝ :=
  (beta k d * (state k d i).q) ^ k - ((state k d i).p:ℝ) ^ k - d i

lemma estimate (hk : 3 ≤ k) (hd : admissible d) (i : ℕ) :
    0 < err k d i ∧ err k d i * (i+1 : ℝ) < 1 := by
  let r := state k d i
  let s := r.step k (d i)
  have h : r.Good k i := state_good hk hd i
  have c := cost h (hd i) hk
  have g : s.Good k (i+1) := good_step h c
  have hc : (r.slope k:ℝ) = (k:ℝ)*(r.p:ℝ)^(k-1) := by simp [slope]
  have hq : (0 : ℝ) < r.q := by exact_mod_cast h.pos
  have hb : (r.p : ℝ) ≤ beta k d * r.q :=
    (div_le_iff₀ hq).mp (contained hk hd i).1
  obtain ⟨hl,hu⟩ := discrepancy h c (β := beta k d) (contained hk hd (i+1))
  have p1 : (1:ℝ) ≤ r.p := by exact_mod_cast (h.pos.trans_le h.lo)
  have cb : (s.q : ℝ)*d i < k*(r.p:ℝ)^(k-1) := by rw [← hc]; exact_mod_cast c.below
  obtain ⟨hp,hh⟩ := trap p1 hb hk hl hu
    (by exact_mod_cast g.pos) (by exact_mod_cast g.aux) cb
  have he : 0 < err k d i := sub_pos.mpr hp
  have eq : (s.q:ℝ) = s.v + (r.q:ℝ) := by exact_mod_cast (next_eq c).2
  have hi : (r.slope k:ℝ) ≤ s.q * (d i:ℝ) + 3*r.q*d i := by exact_mod_cast c.above
  have hr : (r.q:ℝ)^2 + (r.q+(k:ℝ))*d i ≤ s.q * (d i:ℝ) := by exact_mod_cast c.room
  have hkq : (k : ℝ) ≤ r.q := by exact_mod_cast h.large
  have hd0 : (0:ℝ) < d i := by exact_mod_cast (hd i).1
  refine ⟨he,small_error (z := (s.v:ℝ)-k) he hq hd0
     (by exact_mod_cast (hd i).2) (by exact_mod_cast h.scale) ?_ ?_⟩
  · rw [hc,eq] at hi
    change ((beta k d*r.q)^k - (r.p:ℝ)^k - d i) * ((s.v : ℝ)-k) ≤ _
    nlinarith only [hh,hi,mul_le_mul_of_nonneg_right hkq hd0.le]
  · rw [eq] at hr
    linarith only [hr]

end Erdos332.Power
