import SignalSharp

/-! No rounding. Every rational threshold has its exact signed-window meaning. -/
namespace Erdos332.Signal

set_option autoImplicit false

theorem lower_cut {A : Set ℕ} {M p q : ℕ} (hm : 0 < M) (hc : q*M^2 ≤ p)
    (h : width A M) : reaches A p q := by
  intro N
  obtain ⟨k,f,hf,h0,hk,hs⟩ := (sharp hm).mpr h N
  refine ⟨k,f,?_,h0,hk,hs⟩
  intro i hi
  obtain ⟨hs',ha,hl,hz,hv⟩ := hf i hi
  refine ⟨hs',ha,hl,hz,?_⟩
  linarith only [Nat.mul_le_mul_left q hv,Nat.mul_le_mul_right ((f i).length^2) hc]

theorem rational {A : Set ℕ} {p q : ℕ} (hq : 0 < q) :
    reaches A p q ↔ ∃ M : ℕ, 0 < M ∧ q*M^2 ≤ p ∧ width A M := by
  constructor
  · intro h
    let P (m : ℕ) := q*m^2 ≤ p
    have hz : P 0 := by simp [P]
    let m := Nat.findGreatest P (p+1)
    have hm : q*m^2 ≤ p := Nat.findGreatest_spec (Nat.zero_le _) hz
    have ht : p < q*(m+1)^2 := by
      by_contra! hh
      have h1 : (m+1)^2 ≤ q*(m+1)^2 := by
        simpa only [one_mul] using Nat.mul_le_mul_right ((m+1)^2) (show 1 ≤ q from hq)
      have h2 : m+1 ≤ p+1 := by nlinarith [Nat.zero_le m]
      have h3 : m+1 ≤ m := Nat.le_findGreatest (P:=P) h2 hh
      omega
    have hh := upper_cut ht h
    obtain ⟨d,_,h1,h2⟩ := hh 0
    exact ⟨m,by omega,hm,hh⟩
  · rintro ⟨M,hm,hc,h⟩
    exact lower_cut hm hc h

theorem optimal {A : Set ℕ} {M : ℕ} (hm : 0 < M)
    (ha : width A M) (hn : ∀ k < M, ¬width A k)
    (p q : ℕ) (hq : 0 < q) : reaches A p q ↔ q*M^2 ≤ p := by
  refine ⟨fun h => ?_,fun hc => lower_cut hm hc ha⟩
  obtain ⟨k,_,hc,hk⟩ := (rational hq).mp h
  have he : M ≤ k := le_of_not_gt (fun hl => hn k hl hk)
  exact (Nat.mul_le_mul_left q (Nat.pow_le_pow_left he 2)).trans hc

end Erdos332.Signal
