import Blocks332

/-!
# Arbitrarily large steps cannot have proportionally long approximate progressions

The witness is exactly the triangular block walk used in positive_example.
Here L counts steps, so there are L+1 terms. We prove that, given an integer
error allowance C and any fixed K > 0, all sufficiently large steps d satisfy
K * L < d whenever the progression is approximated with error C.
-/

namespace Erdos332.Rise.Separation

open Set

lemma span {C d L n : ℕ} {z : ℤ} (P : Blocks C d L z)
    (hd : 2*C < d) (hn : 1 ≤ n) (he : 8000*C ≤ n)
    (hi : n ≤ d) (hu : 8000000*d ≤ n^5) (hl : 6*n*(n^3+1) ≤ L) :
    n^9 < 6*(6*n*(n^3+1)*d+2*C) := by
  let j := 6*n*(n^3+1)
  have hc (m : ℕ) (hm : m ≤ n^3+1) : P.b 0 + m ≤ P.b (6*n*m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := ih (by omega)
      have hj := (Nat.mul_le_mul_left (6*n) hm).trans hl
      rw [Nat.mul_succ] at hj ⊢
      have hh := P.cross hd hn he hi hu hj
      omega
  have hb : (P.b 0+1)+n^3 ≤ P.b j := by
    have := hc (n^3+1) le_rfl
    unfold j
    omega
  have ht := edge_growth (P.b 0+1) (n^3)
  rw [← pow_mul] at ht
  have hm := edge_monotone hb
  have h₁ := (abs_le.mp (P.err 0 (Nat.zero_le _))).1
  have h₂ := (abs_le.mp (P.err j hl)).2
  have h₃ := point_upper (P.inside 0 (Nat.zero_le _))
  have h₄ := point_lower (P.b j) (P.t j)
  rw [Nat.cast_zero, zero_mul] at h₁
  change n^9 < 6*(j*d+2*C)
  have hi' : 6*(edge (P.b 0+1)) + n^9 ≤ 6*(edge (P.b j)) := by
    exact ht.trans (Nat.mul_le_mul_left _ hm)
  have hj' : edge (P.b j) < edge (P.b 0+1) + j*d + 2*C := by
    exact_mod_cast (show (edge (P.b j) : ℤ) <
      edge (P.b 0+1) + (j:ℤ)*d + 2*C by omega)
  omega

lemma scale {d K B : ℕ} (hK : 0 < K) (hB : 0 < B) (hd : 12*K*B^4 ≤ d) :
    ∃ n ≥ B, 12*K*n^4 ≤ d ∧ d ≤ 192*K*n^4 := by
  let p := fun n : ℕ => 12*K*n^4 ≤ d
  let n := Nat.findGreatest p d
  have hkn : 1 ≤ 12*K := by omega
  have bound (m : ℕ) (h : p m) : m ≤ d := by
    have h₁ : m ≤ m^4 := Nat.le_self_pow (by decide : 4 ≠ 0) m
    exact h₁.trans ((Nat.le_mul_of_pos_left _ hkn).trans h)
  have hnb : B ≤ n := Nat.le_findGreatest (P := p) (bound B hd) hd
  refine ⟨n,hnb,Nat.findGreatest_spec (P := p) (bound B hd) hd, ?_⟩
  have hf : ¬ p (n+1) := by
    intro ht
    have hz : n+1 ≤ n := Nat.le_findGreatest (P := p) (bound _ ht) ht
    omega
  have hj := Nat.pow_le_pow_left (show n+1 ≤ 2*n by omega) 4
  change ¬ 12*K*(n+1)^4 ≤ d at hf
  calc d ≤ 12*K*(n+1)^4 := (lt_of_not_ge hf).le
       _ ≤ 12*K*(2*n)^4 := Nat.mul_le_mul_left _ hj
       _ = 192*K*n^4 := by ring

/-- Uniform in the start z, which may be negative. -/
theorem short_ap (C K : ℕ) (hK : 0 < K) :
    ∃ M : ℕ, ∀ d ≥ M, ∀ (L : ℕ) (z : ℤ), approximates C d L z → K*L < d := by
  let B := 2000000000*(K+C+1)
  have hB : 0 < B := by unfold B;omega
  refine ⟨12*K*B^4, fun d hd L z h => ?_⟩
  by_contra ht
  obtain ⟨P⟩ := decompose h
  obtain ⟨n,hnb,h₁,h₂⟩ := scale hK hB hd
  unfold B at hnb
  have hn : 1 ≤ n := by omega
  have h₃ : n ≤ d :=
    (Nat.le_self_pow (by decide : 4 ≠ 0) n).trans
      ((Nat.le_mul_of_pos_left (n^4) (by omega : 0 < 12*K)).trans h₁)
  have h₄ : 8000000*d ≤ n^5 := by
    calc 8000000*d ≤ 8000000*(192*K*n^4) := Nat.mul_le_mul_left _ h₂
         _ = (1536000000*K)*n^4 := by ring
         _ ≤ n*n^4 := Nat.mul_le_mul_right _ (by omega)
         _ = n^5 := by ring
  have h₅ : 6*n*(n^3+1) ≤ 12*n^4 := by
    have hp : 1 ≤ n^3 := Nat.one_le_pow _ _ hn
    linarith only [Nat.mul_le_mul_left (6*n) hp]
  have h₆ : 6*n*(n^3+1) ≤ L := by
    apply h₅.trans
    apply (Nat.mul_le_mul_left_iff hK).mp
    linarith
  have hs := span P (by omega) hn (by omega) h₃ h₄ h₆
  have hi : 6*n*(n^3+1)*d ≤ 12*n^4*(192*K*n^4) := Nat.mul_le_mul h₅ h₂
  have hj := Nat.mul_le_mul_right (n^8) (show 13824*K+12*C ≤ n by omega)
  have hk := Nat.mul_le_mul_left (12*C) (show 1 ≤ n^8 from Nat.one_le_pow _ _ hn)
  linarith only [hs,hi,hj,hk]

end Erdos332.Rise.Separation
