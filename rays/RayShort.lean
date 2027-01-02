import RayIslands

/-! A test asking only for the value one at two sites, for the family of islands. -/
noncomputable section
namespace Erdos332.Rays
set_option autoImplicit false

def offset (α : ℝ) (n : ℕ) := ⌈(n:ℝ)*nearestError (α*n)⌉₊

def onesClose (g : ℕ → ℕ) : Prop :=
  ∀ H : ℕ, 0 < H → ∃ n k : ℕ, H ≤ k ∧ H*k ≤ n ∧ g n = 1 ∧ g (n+k) = 1

/-- Two hits on a short multiplicative interval. -/
theorem forward {α : ℝ} (ha : small α) : onesClose (offset α) := by
  intro H hH
  let m := 32*H
  have hm : 32 ≤ m := by unfold m; omega
  obtain ⟨p,q,hq,_,he,hu⟩ := select ha (16+H) (show 0 < (m:ℝ)^2 by positivity)
  have both : ∀ t : ℕ, 1 ≤ t → t ≤ m → offset α (q*t) = 1 := by
    intro t ht ht'
    have s := spread (h := 1) (p := p) (q := q) (m := m) (t := t) (α := α)
      (by decide) (by omega) (by omega) (by omega) (by linarith only [hu])
    rw [offset,s]
    have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hpos : 0 < (q:ℝ)*|α*q-p| := mul_pos hq' he
    have le := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) t)
      (show (t:ℝ) ≤ m by exact_mod_cast ht') 2) hpos.le
    have lo := Nat.ceil_pos.mpr (mul_pos hpos (show 0 < (t:ℝ)^2 by positivity))
    have hi := Nat.ceil_le.mpr (show (q:ℝ)*|α*q-p| * (t:ℝ)^2 ≤ (↑(1:ℕ):ℝ) by
      push_cast; exact le.trans hu.le)
    omega
  refine ⟨q*H,q,by omega,le_of_eq (Nat.mul_comm H q),both H hH (by unfold m;omega),?_⟩
  rw [← Nat.mul_succ]
  exact both (H+1) (by omega) (by unfold m;omega)

theorem one_bounds {α : ℝ} {n : ℕ} (h : offset α n = 1) :
    0 < nearestError (α*n) ∧ (n:ℝ)*nearestError (α*n) ≤ 1 := by
  unfold offset at h
  have lo : 0 < (n:ℝ)*nearestError (α*n) := Nat.ceil_pos.mp (by omega)
  have hi := Nat.le_ceil ((n:ℝ)*nearestError (α*n))
  rw [h,Nat.cast_one] at hi
  exact ⟨pos_of_mul_pos_right lo (Nat.cast_nonneg _),hi⟩

theorem integer_sep {a b : ℕ} (hne : a ≠ b) : 1 ≤ |(a:ℝ) - b| := by
  rcases Nat.lt_or_gt_of_ne hne with e|e
  · have hi : (a:ℝ)+1 ≤ b := by exact_mod_cast e
    rw [abs_of_nonpos (by linarith : (a:ℝ)-b ≤ 0)]
    linarith
  · have hi : (b:ℝ)+1 ≤ a := by exact_mod_cast e
    rw [abs_of_nonneg (by linarith : 0 ≤ (a:ℝ)-b)]
    linarith

theorem no_zero {α : ℝ} {n k H : ℕ} (hH : 2 ≤ H) (hk : H ≤ k) (hn : H*k ≤ n)
    (h : offset α n = 1) (p : ℕ) : 0 < |α*k-p| := by
  obtain ⟨lo,hi⟩ := one_bounds h
  apply abs_pos.mpr
  intro heq
  have e := sub_eq_zero.mp heq
  let a := ⌊α*n+1/2⌋₊
  have id : (k:ℝ)*nearestError (α*n) = |(↑(p*n):ℝ) - ↑(k*a)| := by
    unfold nearestError
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),← abs_mul]
    push_cast
    rw [← e]
    unfold a
    congr 1
    ring
  have hkp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have low := mul_pos hkp lo
  have hne : p*n ≠ k*a := by
    intro eq
    rw [id,eq,sub_self,abs_zero] at low
    exact (lt_irrefl _ low)
  have h₁ := integer_sep hne
  rw [← id] at h₁
  have rel : 2*k ≤ n := (Nat.mul_le_mul_right _ hH).trans hn
  have rel' : (2:ℝ)*k ≤ n := by exact_mod_cast rel
  linarith only [hi,h₁,mul_le_mul_of_nonneg_right rel' lo.le]

end Erdos332.Rays
