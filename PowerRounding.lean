import PowerEstimate

noncomputable section
namespace Erdos332.Power
open Set
variable {k : ℕ} {d : ℕ → ℕ}

lemma dilation (hk : 3 ≤ k) (hd : admissible d) (i t : ℕ) (ht : 0 < t) (h : t^k ≤ i+1) :
    let r := state k d i
    let x := (beta k d * (↑(r.q*t) : ℝ)) ^ k
    let l := (r.p*t)^k + t^k * d i
    (l : ℝ) < x ∧ x < (l:ℝ) + 1 := by
  dsimp only
  obtain ⟨hl,hu⟩ := estimate hk hd i
  have E : (t : ℝ)^k ≤ i+1 := by exact_mod_cast h
  have A := mul_pos hl (pow_pos (show (0:ℝ) < t by exact_mod_cast ht) k)
  have B := (mul_le_mul_of_nonneg_left E hl.le).trans_lt hu
  unfold err at A B
  push_cast
  rw [← mul_assoc, mul_pow, mul_pow]
  constructor <;> linarith only [A,B]

lemma rounded (hk : 3 ≤ k) (hd : admissible d) (i t : ℕ) (ht : 0 < t) (h : t^k ≤ i+1) :
    ⌊(beta k d * (↑((state k d i).q*t) : ℝ)) ^ k⌋₊ =
      ((state k d i).p*t)^k + t^k * d i := by
  obtain ⟨lo,hi⟩ := dilation hk hd i t ht h
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans lo.le)).mpr ⟨lo.le,hi⟩

lemma non_integral (hk : 3 ≤ k) (hd : admissible d) : nonIntegral k (beta k d) := by
  intro n hn m hm
  let i := n^k
  obtain ⟨lo,hi⟩ := dilation hk hd i n hn (Nat.le_succ _)
  let r := state k d i
  have C : (beta k d * (↑(r.q*n) : ℝ)) ^ k = ↑(m*r.q^k : ℕ) := by
    push_cast
    rw [mul_comm (r.q:ℝ), ← mul_assoc, mul_pow, hm]
  rw [C] at lo hi
  have lo' : (r.p*n)^k + n^k*d i < m*r.q^k := by exact_mod_cast lo
  have hi' : m*r.q^k < (r.p*n)^k + n^k*d i + 1 := by exact_mod_cast hi
  omega

lemma many (hk : 3 ≤ k) (hd : admissible d) {a : ℕ} (ha : returns d a)
    (t : ℕ) (ht : 1 ≤ t) (N : ℕ) :
    ∃ m n : ℕ, N ≤ m ∧ N ≤ n ∧
       ⌊(beta k d * n) ^ k⌋₊ = m ^ k + t ^ k * a := by
  obtain ⟨i,hi,e⟩ := ha (N+t^k)
  let r := state k d i
  have H := state_big hk hd i
  have hp := (state_good hk hd i).lo
  refine ⟨r.p*t,r.q*t,?_,?_,?_⟩
  · exact le_trans (show N ≤ r.p by unfold r; omega) (by simpa using Nat.mul_le_mul_left r.p ht)
  · exact le_trans (show N ≤ r.q by unfold r; omega) (by simpa using Nat.mul_le_mul_left r.q ht)
  · rw [← e]
    exact rounded hk hd i t ht (by omega)

end Erdos332.Power
