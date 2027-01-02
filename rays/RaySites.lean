import RayBurst

/-! Inspect the two sites after known starts, not pairs at growing distances. -/
noncomputable section
namespace Erdos332.Rays
open Set
open scoped Classical
set_option autoImplicit false

def separated (s : ℕ → ℕ) := ∀ n : ℕ, s n + n + 1 ≤ s (n+1)

def twoBits (s : ℕ → ℕ) (A : Set ℕ) : Prop :=
  ∀ H : ℕ, 0 < H → ∃ n k : ℕ, H ≤ k ∧ H*k ≤ n ∧
    s n + 1 ∈ A ∧ s (n+k) + 1 ∈ A

theorem starts {s : ℕ → ℕ} (hs : separated s) (n : ℕ) : n ≤ s n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have := hs n
    omega

theorem small_offset {α : ℝ} (ha : 0 ≤ α) (n : ℕ) : offset α n ≤ n := by
  have hx : 0 ≤ α*n+1/2 := by positivity
  have he : nearestError (α*n) ≤ 1 := by
    unfold nearestError
    apply abs_le.mpr
    constructor <;> linarith only [Nat.floor_le hx,Nat.lt_floor_add_one (α*n+1/2)]
  exact Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n))

theorem site_iff {s : ℕ → ℕ} (hs : separated s) {α : ℝ} (ha : 0 ≤ α)
    {n : ℕ} (hn : 1 ≤ n) : s n + 1 ∈ islands s α ↔ offset α n = 1 := by
  have sm : Monotone s := monotone_nat_of_le_succ (fun i => by have := hs i; omega)
  constructor
  · rintro ⟨i,_,he⟩
    change s n + 1 = s i ∨ s n + 1 = s i + offset α i at he
    rcases lt_trichotomy i n with h|h|h
    · have h₁ := (hs i).trans (sm h)
      have := small_offset ha i
      omega
    · subst i
      omega
    · have h₂ := (hs n).trans (sm h)
      omega
  · intro h
    exact ⟨n,hn,Or.inr (congrArg (s n + ·) h.symm)⟩

theorem twoBits_iff {s : ℕ → ℕ} (hs : separated s) {α : ℝ} (ha : 0 ≤ α) :
    twoBits s (islands s α) ↔ small α := by
  rw [← burst_iff ha]
  have low : ∀ H k n : ℕ, 0 < H → H ≤ k → H*k ≤ n → 1 ≤ n := by
    intro H k n h₁ h₂ h₃
    exact (Nat.mul_pos h₁ (h₁.trans_le h₂)).trans_le h₃
  constructor
  · intro a H hH
    obtain ⟨n,k,hk,hn,p,q⟩ := a H hH
    have := low H k n hH hk hn
    exact ⟨n,k,hk,hn,(site_iff hs ha this).mp p,(site_iff hs ha (by omega)).mp q⟩
  · intro a H hH
    obtain ⟨n,k,hk,hn,p,q⟩ := a H hH
    have := low H k n hH hk hn
    exact ⟨n,k,hk,hn,(site_iff hs ha this).mpr p,(site_iff hs ha (by omega)).mpr q⟩

theorem read_two {s : ℕ → ℕ} (hs : separated s) {α : ℝ}
    (ha : 0 ≤ α) (hy : twoBits s (islands s α)) : D_A (islands s α) = univ :=
  islands_full (starts hs) ((twoBits_iff hs ha).mp hy)

end Erdos332.Rays
