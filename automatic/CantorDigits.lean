import CantorDefs

/-!
# Binary indices evaluated in base three

The low digits control addition and complementation in each finite block.
The final lemma represents two consecutive differences with adjacent
upper indices, arbitrarily far along the sequence.
-/

namespace Erdos332.Cantor

theorem e_zero : e 0 = 0 := by
  rw [e]
  simp

private theorem e_split (n : ℕ) : e n = 3 * e (n / 2) + n % 2 := by
  by_cases hn : n = 0
  · subst n
    simp [e_zero]
  · rw [e.eq_1 n, dite_eq_right hn]

theorem e_even (n : ℕ) : e (2*n) = 3*e n := by
  rw [e_split, show 2*n / 2 = n by omega]
  omega

theorem e_odd (n : ℕ) : e (2*n+1) = 3*e n+1 := by
  rw [e_split, show (2*n+1) / 2 = n by omega]
  omega

private theorem e_step (n : ℕ) : e n + 1 ≤ e (n+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [e_split n, e_split (n+1)]
    by_cases hn : (n+1)/2 = n/2
    · rw [hn]
      omega
    · rw [show (n+1)/2 = n/2 + 1 by omega]
      have := ih (n/2) (by omega)
      omega

theorem e_mono : Monotone e := by
  apply monotone_nat_of_le_succ
  intro i
  exact Nat.le_of_succ_le (e_step i)

theorem e_ge (n : ℕ) : n ≤ e n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ i ih => exact (Nat.succ_le_succ ih).trans (e_step i)

/-- A carry in the binary index increases its ternary value by at least
the cost of the two lower digits. -/
theorem e_super (i j : ℕ) : e i + e j ≤ e (i+j) := by
  generalize he : i + j = t
  induction t using Nat.strong_induction_on generalizing i j with
  | ind t ih =>
    by_cases ht : t = 0
    · have h₁ : i = 0 := by omega
      have h₂ : j = 0 := by omega
      simp [ht, h₁, h₂, e_zero]
    have lower := ih (i/2 + j/2) (by omega) (i/2) (j/2) rfl
    rw [e_split i, e_split j, e_split t]
    by_cases hc : t/2 = i/2 + j/2
    · rw [hc]
      omega
    · rw [show t/2 = i/2 + j/2 + 1 by omega]
      have := e_step (i/2 + j/2)
      omega

theorem e_block (r i j : ℕ) (hj : j < 2^r) :
    e (2^r*i + j) = 3^r * e i + e j := by
  induction r generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [this, e_zero]
  | succ r ih =>
    rw [Nat.pow_succ] at hj
    rw [Nat.pow_succ, Nat.mul_right_comm (2^r) 2 i, Nat.pow_succ,
      Nat.mul_right_comm (3^r) 3 (e i), e_split (2^r * i * 2 + j), e_split j]
    rw [show (2^r*i*2+j)/2 = 2^r*i + j/2 by omega, ih (j/2) (by omega)]
    omega

theorem e_whole (r : ℕ) : 2*e (2^r-1)+1 = 3^r := by
  induction r with
  | zero => simp [e_zero]
  | succ r ih =>
    have hp : 0 < 2^r := Nat.pow_pos (by decide)
    rw [Nat.pow_succ, show 2^r*2-1 = 2*(2^r-1)+1 by omega, e_odd, Nat.pow_succ]
    omega

theorem e_mirror (r j : ℕ) (hj : j < 2^r) :
    e (2^r-1-j) + e j = e (2^r-1) := by
  induction r generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [this, e_zero]
  | succ r ih =>
    rw [Nat.pow_succ] at hj
    rw [Nat.pow_succ, e_split (2^r*2-1-j), e_split j, e_split (2^r*2-1),
      show (2^r*2-1-j)/2 = 2^r-1-j/2 by omega, show (2^r*2-1)/2 = 2^r-1 by omega]
    have := ih (j/2) (by omega)
    omega

theorem e_scale (k : ℕ) (hk : 0 < k) :
    ∃ r : ℕ, k ≤ 2^r ∧ e (2^r-1) ≤ 2 * e (k-1) := by
  have ex : ∃ r : ℕ, k ≤ 2^r := ⟨k, Nat.lt_two_pow_self.le⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  cases eq : Nat.find ex with
  | zero => simp [e_zero]
  | succ r =>
    have hk' : ¬ k ≤ 2^r := Nat.find_min ex (show r < Nat.find ex by omega)
    have h := e_mono (show 2^r ≤ k-1 by omega)
    have one : e 1 = 1 := by simpa [e_zero] using e_odd 0
    have base := e_block r 1 0 (Nat.pow_pos (by decide))
    simp only [one, e_zero, Nat.mul_one, Nat.add_zero] at base
    have total := e_whole (r+1)
    rw [Nat.pow_succ 3] at total
    omega

/-- Consecutive target differences can share adjacent upper indices.
The three residue classes of the target give the three carry rules. -/
theorem e_carry (q N : ℕ) :
    ∃ i j u : ℕ, N ≤ i ∧ N ≤ j ∧ N ≤ u ∧
      e j = e i + q ∧ e (j+1) = e u + (q+1) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases hq : q = 0
    · subst q
      refine ⟨2*N,2*N,2*N,by omega,by omega,by omega,rfl,?_⟩
      rw [e_even, e_odd]
    by_cases h₀ : q % 3 = 0
    · obtain ⟨a,b,_,ha,hb,_,h,_⟩ := ih (q/3) (by omega)
      refine ⟨2*a,2*b,2*a,by omega,by omega,by omega,?_,?_⟩
      · rw [e_even, e_even]
        omega
      · rw [e_odd, e_even]
        omega
    by_cases h₁ : q % 3 = 1
    · obtain ⟨a,b,c,ha,hb,hc,h,h'⟩ := ih (q/3) (by omega)
      refine ⟨2*a,2*b+1,2*c+1,by omega,by omega,by omega,?_,?_⟩
      · rw [e_odd, e_even]
        omega
      · rw [show 2*b+1+1 = 2*(b+1) by omega, e_even, e_odd]
        omega
    · obtain ⟨a,b,_,ha,hb,_,h,_⟩ := ih (q/3+1) (by omega)
      refine ⟨2*a+1,2*b,2*a+1,by omega,by omega,by omega,?_,?_⟩
      · rw [e_even, e_odd]
        omega
      · rw [e_odd, e_odd]
        omega

#print axioms e_zero
#print axioms e_even
#print axioms e_odd
#print axioms e_mono
#print axioms e_ge
#print axioms e_super
#print axioms e_block
#print axioms e_whole
#print axioms e_mirror
#print axioms e_scale
#print axioms e_carry

end Erdos332.Cantor
