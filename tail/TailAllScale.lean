import TailEndpoint
import TailAnswer

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! Exact dyadic cutoffs with the original polynomial horizon,
at *every* radius. No limiting or rounding error in the threshold. -/
variable {A : Set ℕ} {k R u : ℕ}

theorem enough_depth (h : 2 ≤ k) : 2^k ≤ stairs k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    rw [pow_succ,stairs]
    have := jump (stairs n)
    omega

theorem cost_bound (hk : 2 ≤ k) (hr : stairs k ≤ R) :
    budget k (2*R) (premium k R) R < horizon R := by
  have he : k ≤ R := (stairs_strict.id_le k).trans hr
  have hl := (enough_depth hk).trans hr
  have hh : 1 ≤ R := by omega
  have hn : 1 ≤ R*R := Nat.mul_pos hh hh
  have h1 : k*(2*R)+2 ≤ 4*R^2 := by
    have := Nat.mul_le_mul_right (2*R) he
    nlinarith
  have h2 : premium k R ≤ 3*R^2 := by
    have := Nat.mul_le_mul (show 2*R+1 ≤ 3*R by omega) hl
    unfold premium
    nlinarith
  have h3 : cost (2*R) (premium k R) R ≤ 8*R^3 := by
    unfold cost
    have := Nat.mul_le_mul_right R h2
    have := Nat.mul_le_mul_left (R^2) hh
    nlinarith
  have hv : 0 < R^5 := Nat.pow_pos hh
  calc
    _ ≤ 4*R^2 * (8*R^3) := Nat.mul_le_mul h1 h3
    _ = 32*R^5 := by ring
    _ < 64*R^6 := by have := Nat.mul_le_mul_left (R^5) hh; nlinarith
    _ = ((2*R)^2)^3 := by ring
    _ ≤ horizon R := Nat.pow_le_pow_left (Nat.le_add_right (spanTime R) 2) 3

theorem endpoint (hk : 2 ≤ k)
    (h : horizon R ≤ 2^k * mass A u (horizon R)) :
    test (trim A (u+R)) (u+horizon R) k R := by
  by_cases hr : stairs k ≤ R
  · have hh := cost_bound hk hr
    apply weighted (endpoint_rule hk) (by have := roomy R;omega)
    have hm := Nat.mul_le_mul_left (2*R+1) h
    rw [← Nat.mul_assoc] at hm
    exact lt_of_lt_of_le (by rw [Nat.add_mul,one_mul];omega) hm
  exact fun _ hs => (unconditional hs (by omega)).elim

theorem anchored_endpoint (hk : 2 ≤ k)
    (h : horizon R ≤ 2^k * hits A (horizon R)) :
    inspect A k R := by
  have he : mass A 0 (horizon R) = hits A (horizon R) := by
    simp [mass,hits]
  rw [← he] at h
  have := endpoint hk h
  rw [zero_add,zero_add] at this
  exact this

theorem quarter (h : horizon R ≤ 4 * hits A (horizon R)) :
    pass A R ∧ tolerance A R ≤ allowance (obstruction A R) := by
  have hh := (two A R).mp (anchored_endpoint (k := 2) le_rfl h)
  exact ⟨hh,early_lower A hh⟩

def atLeast (A : Set ℕ) (k : ℕ) := ∀ n : ℕ, ∃ u, n ≤ 2^k * mass A u n

theorem exact_threshold (hk : 2 ≤ k) (h : atLeast A k) (R : ℕ) :
    ∃ u, test (trim A (u+R)) (u+horizon R) k R := by
  obtain ⟨u,hu⟩ := h (horizon R)
  exact ⟨u,endpoint hk hu⟩

theorem prefix_tail (hk : 2 ≤ k) (t : ℕ) (h : ∀ n ≥ t, n ≤ 2^k * hits A n) :
    ∀ R ≥ t, inspect A k R := by
  intro r hr
  exact anchored_endpoint hk (h _ (by have := roomy r;omega))

end Erdos332.Quota.Law.Fixed.Inspection.Tail
