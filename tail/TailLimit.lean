import TailDensity

namespace Erdos332.Quota.Law.Fixed.Inspection.Tail
set_option autoImplicit false

/-! Positive upper Banach density in the infimum of suprema
form. The supremum at a given interval length is attained.
All inequalities here are integer inequalities. -/
variable {A : Set ℕ} {R k q : ℕ}

def factor (k : ℕ) := (2*k+2) * (1+2*2^k)
def startAt (q k : ℕ) := q * factor k + 1

theorem cheap (h : startAt q k ≤ R) : q * fee k R < horizon R := by
  have hr : 1 ≤ R := by unfold startAt at h;omega
  have hh : q*factor k < R := h
  have h1 : k * (2 * R) + 2 ≤ (2*k+2)*R := by linarith
  have h2 : debit (2^k) R ≤ (1+2*2^k)*R := by
    have := Nat.mul_le_mul_left (2^k) hr
    unfold debit
    linarith
  calc
    _ ≤ q * (((2*k+2)*R) * ((1+2*2^k)*R)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = (q * factor k) * R^2 := by unfold factor;ring
    _ < R * R^2 := Nat.mul_lt_mul_of_pos_right hh (by positivity)
    _ = R^3 := by ring
    _ ≤ horizon R := Nat.pow_le_pow_left (show R ≤ spanTime R+2 by have := span_ge R;omega) _

theorem slack {n : ℕ} (ht : startAt q k ≤ R)
    (h : (q+1) * horizon R ≤ q * (2^k*n)) :
    horizon R + fee k R < 2^k*n := by
  by_contra! h'
  have := Nat.mul_le_mul_left q h'
  rw [Nat.mul_add] at this
  rw [Nat.succ_mul] at h
  have := cheap ht
  omega

def lowerAbove (A : Set ℕ) (k : ℕ) :=
  ∃ q t, ∀ n ≥ t, (q+1)*n ≤ q*(2^k * hits A n)

def upperAbove (A : Set ℕ) (k : ℕ) :=
  ∃ q : ℕ, ∀ n : ℕ, ∃ u, (q+1)*n ≤ q*(2^k * mass A u n)

def positive (A : Set ℕ) :=
  ∃ c : ℕ, ∀ n : ℕ, ∃ u, n ≤ c * mass A u n

def lifted (A : Set ℕ) :=
  ∃ k t, ∀ R ≥ t, ∃ u, test (trim A (u+R)) (u+horizon R) k R

theorem fixed_mass (h : lowerAbove A k) : ∃ t, ∀ R ≥ t, inspect A k R := by
  obtain ⟨q,t,hq⟩ := h
  refine ⟨t + startAt q k,fun r hr => finite_prefix A k r ?_⟩
  have := roomy r
  exact slack (by omega : startAt q k ≤ r) (hq _ (by omega))

theorem shifted_mass (h : upperAbove A k) :
    ∃ t, ∀ R ≥ t, ∃ u, test (trim A (u+R)) (u+horizon R) k R := by
  obtain ⟨q,hq⟩ := h
  refine ⟨startAt q k,fun r hr => ?_⟩
  obtain ⟨u,hu⟩ := hq (horizon r)
  have := roomy r
  exact ⟨u,finite_density (by omega) (slack hr hu)⟩

theorem all_positive (h : positive A) : lifted A := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,shifted_mass ⟨c,fun n => ?_⟩⟩
  obtain ⟨u,hu⟩ := hc n
  have he : c+1 ≤ 2^c := Nat.lt_two_pow_self
  exact ⟨u,calc
    _ ≤ (c+1)*(c*mass A u n) := Nat.mul_le_mul_left _ hu
    _ ≤ 2^c*(c*mass A u n) := Nat.mul_le_mul_right _ he
    _ = _ := by ring⟩

theorem lift_stable (h : stable A) : lifted A := by
  obtain ⟨k,t,hk⟩ := h
  refine ⟨k,t,fun r hr => ⟨0,?_⟩⟩
  rw [zero_add,zero_add]
  exact hk _ hr

theorem lift_sound (h : lifted A) : HasBoundedGaps (D_A A) := by
  obtain ⟨k,t,hk⟩ := h
  exact translated_sound ⟨k,fun r => ⟨r+t,by omega,hk _ (by omega)⟩⟩

theorem lift_transfer {B : Set ℕ} {t : ℕ} (ht : ∀ i ≥ t, i ∈ A ↔ i ∈ B)
    (h : lifted A) : lifted B := by
  obtain ⟨k,n,hk⟩ := h
  refine ⟨k,t+n,fun r hr => ?_⟩
  obtain ⟨u,hu⟩ := hk r (by omega)
  rw [same_trim ht (by omega : t ≤ u+r)] at hu
  exact ⟨u,hu⟩

end Erdos332.Quota.Law.Fixed.Inspection.Tail
