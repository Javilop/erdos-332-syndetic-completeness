import PowerLabels

/-! # Sharp windows and one common translation obstruction

There is no need for valuations in the formal proof. A number of the form
2^(ki) times twice an odd integer cannot be a k-th power times an odd
integer, by elementary descent. This excludes every difference of the
listed shifts, and also the central point in the sharpness test.
-/
noncomputable section
namespace Erdos332.Power
open Set
open scoped Classical

variable {k : ℕ} {x : MatrixBits}

private theorem odd_obstruction (hk : 2 ≤ k) {u v : ℕ} (hu : Odd u) (hv : Odd v)
    (i t : ℕ) : 2^(k*i) * (2*u) ≠ t^k * v := by
  induction i generalizing t with
  | zero =>
    simp only [mul_zero,pow_zero,one_mul]
    intro he
    rcases Nat.even_or_odd t with ht|ht
    · obtain ⟨b,hb⟩ := ht
      rw [hb,← two_mul,mul_pow] at he
      obtain ⟨w,hw⟩ := Nat.pow_dvd_pow 2 hk
      rw [hw] at he
      have := Nat.odd_iff.mp hu
      have eq : 2*u = 4*(w*b^k*v) := by rw [he]; ring
      omega
    · have hodd := Nat.odd_iff.mp ((ht.pow : Odd (t^k)).mul hv)
      omega
  | succ i ih =>
    intro he
    rcases Nat.even_or_odd t with ht|ht
    · obtain ⟨b,hb⟩ := ht
      rw [hb,← two_mul,mul_pow,Nat.mul_succ k i,pow_add] at he
      apply ih b
      apply Nat.mul_left_cancel (n := 2^k) (by positivity)
      calc
        _ = 2^(k*i)*2^k*(2*u) := by ring
        _ = _ := by rw [he]; ring
    · have hodd := Nat.odd_iff.mp ((ht.pow : Odd (t^k)).mul hv)
      rw [← he,← mul_assoc,mul_comm (2^(k*(i+1))) 2,mul_assoc] at hodd
      omega

/-- All the coded hulls lie in k-th powers times odd multipliers. -/
theorem stream_factor (hk : 1 ≤ k) {z : ℤ} (hz : z ∈ hull k (stream k x)) :
    ∃ t v : ℕ, Odd v ∧ z.natAbs = t^k * v := by
  rcases hz with h | ⟨t,a,_,ha,he⟩
  · exact ⟨0,1,odd_one,by simp [h,zero_pow (by omega : k ≠ 0)]⟩
  rcases (stream_returns hk x a).mp ha with rfl | ⟨m,_,r,rfl⟩
  · exact ⟨t,1,odd_one,he⟩
  · refine ⟨t*2^m,2*r+1,⟨r,rfl⟩,?_⟩
    rw [he,oddLabel,mul_pow,← pow_mul,mul_comm m k,mul_assoc]

theorem stream_forbidden (hk : 2 ≤ k) {z : ℤ} {u : ℕ} (hu : Odd u)
    {i : ℕ} (he : z.natAbs = 2^(k*i) * (2*u)) : z ∉ hull k (stream k x) := by
  intro hz
  obtain ⟨t,v,hv,ht⟩ := stream_factor (by omega) hz
  exact odd_obstruction hk hu hv i t (he.symm.trans ht)

def spread (k i : ℕ) : ℕ := 2^(k*i) * 2

theorem spread_strict (hk : 2 ≤ k) : StrictMono (spread k) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hp : 2 ≤ 2^k := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n := 2) (by omega) (by omega : 1 ≤ k)
  have ht : 0 < 2^(k*i) := by positivity
  unfold spread
  rw [Nat.mul_succ k i,pow_add]
  nlinarith

/-- One fixed increasing sequence of shifts avoids every nonzero
recurring difference, for every input to the reduction. -/
theorem spread_avoids (hk : 2 ≤ k) {i j : ℕ} (hij : i < j) :
    (↑(spread k j) - ↑(spread k i) : ℤ) ∉ hull k (stream k x) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hij.le
  have hp : 1 ≤ k*l := Nat.mul_pos (by omega) (by omega)
  obtain ⟨w,hw⟩ := Nat.pow_dvd_pow 2 hp
  rw [pow_one] at hw
  have hwpos : 0 < w := by
    have := Nat.two_pow_pos (k*l)
    omega
  have hu : Odd (2^(k*l)-1) := Nat.odd_iff.mpr (by omega)
  apply stream_forbidden (x := x) hk hu (i := i)
  have hs := spread_strict hk hij
  have he : spread k (i+l) = spread k i + 2^(k*i) * (2 * (2^(k*l)-1)) := by
    have ha : 1 + (2^(k*l)-1) = 2^(k*l) := by omega
    unfold spread
    rw [mul_add,pow_add]
    conv_lhs => rw [← ha]
    ring
  omega

/-- If every frequent index is at least m, put q = 2^(km).
No hull point lies strictly between M^k + q and M^k + 3q for M = 4q. -/
theorem stream_hole (hk : 2 ≤ k) {m : ℕ} (hm : ∀ l, frequent x l → m ≤ l)
    {q : ℕ} (hq : q = 2^(k*m)) {z : ℤ}
    (hlo : (4*q)^k + q < z.natAbs) (hhi : z.natAbs < (4*q)^k + 3*q) :
    z ∉ hull k (stream k x) := by
  have hp : 0 < q := by rw [hq]; positivity
  intro hz
  rcases hz with h | ⟨t,a,ht,ha,he⟩
  · omega
  have hdiv : q ∣ z.natAbs := by
    rcases (stream_returns (by omega : 1 ≤ k) x a).mp ha with rfl | ⟨l,hl,r,rfl⟩
    · rw [mul_one] at he
      rcases le_or_gt t (4*q) with hle | hgt
      · have := Nat.pow_le_pow_left hle k
        omega
      · have := (powers_grow hk (4*q)).trans (Nat.pow_le_pow_left hgt k)
        omega
    · rw [he,hq]
      exact dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (Nat.mul_le_mul_left _ (hm l hl))) _) _
  let b := (4*q)^(k-1)
  have heq : (4*q)^k = 4*q*b := by
    unfold b
    conv_lhs => rw [show k = k-1+1 by omega, pow_succ']
  have he₁ : (4*q)^k + q = q*(4*b+1) := by rw [heq]; ring
  have he₂ : (4*q)^k + 3*q = q*(4*b+3) := by rw [heq]; ring
  obtain ⟨w,hw⟩ := hdiv
  rw [he₁,hw] at hlo
  rw [he₂,hw] at hhi
  have hw₁ := (Nat.mul_lt_mul_left hp).mp hlo
  have hw₂ := (Nat.mul_lt_mul_left hp).mp hhi
  have hw₃ : w = 2*(2*b+1) := by omega
  apply stream_forbidden (x := x) hk (show Odd (2*b+1) from ⟨b,rfl⟩)
    (i := m) (z := z) (by rw [hw,hw₃,← hq])
  exact Or.inr ⟨t,a,ht,ha,he⟩

/-- For every window length the answer is determined by a threshold on the
first frequent column. In particular its absence is exactly unbounded gaps. -/
theorem stream_window_iff (hk : 2 ≤ k) (x : MatrixBits) (L : ℕ) :
    (∀ z : ℤ, ∃ d ∈ hull k (stream k x), z ≤ d ∧ d < z + ↑L) ↔
      ∃ m, frequent x m ∧ 2 * 2^(k*m) ≤ L := by
  constructor
  · intro h
    have hpos : 0 < L := by
      obtain ⟨d,_,hl,hu⟩ := h 0
      omega
    have hex : ∃ m, frequent x m := (stream_iff hk x).mp ⟨L,hpos,h⟩
    let m := Nat.find hex
    refine ⟨m,Nat.find_spec hex,?_⟩
    by_contra! hsmall
    let q := 2^(k*m)
    change L < 2*q at hsmall
    obtain ⟨z,hz,hlo,hhi⟩ := h ↑((4*q)^k + q + 1)
    have hm : ∀ l, frequent x l → m ≤ l := fun _ h' => Nat.find_min' hex h'
    exact stream_hole hk hm (show q = _ from rfl) (by omega) (by omega) hz
  · rintro ⟨m,hm,hL⟩ z
    obtain ⟨d,hd,hl,hu⟩ := odd_coset_bounded (by positivity) (stream_coset k hm) z
    exact ⟨d,hd,hl,by omega⟩

end Erdos332.Power
