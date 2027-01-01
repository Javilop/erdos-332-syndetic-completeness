import BarNumbers

namespace Erdos332.Quota.Law.Fixed.Inspection
set_option autoImplicit false

/-! Sharp length for a full strip inside a single interval. -/

def stair : ℕ → ℕ
  | 0 => 0
  | i+1 => stair i + (i+2)

def needed (r : ℕ) := r + stair r

theorem size_needed (r : ℕ) : 2*needed r = r*r + 5*r := by
  unfold needed
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [stair]
    nlinarith

theorem steps {i j : ℕ} (h : i < j) : stair i + (i+1) < stair j := by
  have hh : StrictMono stair :=
    strictMono_nat_of_lt_succ fun i => by rw [stair]; omega
  have := hh.monotone (show i+1 ≤ j from h)
  rw [stair] at this
  omega

theorem grew : StrictMono needed :=
  strictMono_nat_of_lt_succ fun i => by unfold needed; rw [stair]; omega

theorem roomy (r : ℕ) : needed r + r < horizon r := by
  have hh : r ≤ spanTime r := span_ge r
  have := size_needed r
  have : (r+2)^3 ≤ (spanTime r+2)^3 :=
    Nat.pow_le_pow_left (by omega) _
  unfold horizon anchor
  nlinarith [Nat.zero_le (r^3), Nat.zero_le (r^2)]

theorem margin {r : ℕ} (hr : 0 < r) : needed (r-1) + r < allowance r := by
  have hx : r*r ≥ r := Nat.le_mul_of_pos_right _ hr
  have := grew (show r-1 < r by omega)
  have := size_needed r
  have : needed r + r ≤ spanTime r := by unfold spanTime; nlinarith
  have := allot r
  omega

theorem fit_inside {A : Set ℕ} {N t : ℕ} (hn : needed t ≤ N)
    (ha : ∀ i < needed t, i ∈ A) : stripe A N t 1 := by
  let x (i : ℕ) := t + stair i
  have lim (i : ℕ) (h : i < t) : x i + (i+1) < needed t := by
    have := steps h
    unfold x needed
    omega
  refine ⟨x,⟨fun i hi => ⟨Nat.le_add_right _ _,lt_of_lt_of_le (lim i hi) hn,
    ha _ (by have := lim i hi; omega)⟩,?_⟩,?_⟩
  · intro i j hij _
    have := steps hij
    unfold x
    omega
  intro z hz
  exact ⟨z,le_rfl,by omega,ha _ (lim z hz)⟩

theorem minimum_span {A : Set ℕ} {N t : ℕ} {x : ℕ → ℕ} (ht : 0 < t)
    (hx : rowOK A N t x) : needed t ≤ x (t-1)+t+1 := by
  have h (i : ℕ) (hi : i < t) : t + stair i ≤ x i := by
    induction i with
    | zero => rw [stair,Nat.add_zero]; exact (hx.1 _ hi).1
    | succ i ih =>
      have := hx.2 i (i+1) (by omega) hi
      have := ih (by omega)
      rw [stair]
      omega
  obtain _|j := t
  · omega
  have := h j (by omega)
  unfold needed
  rw [stair, Nat.succ_sub_one]
  omega

end Erdos332.Quota.Law.Fixed.Inspection
