import OvGap

/-! One certificate per height. A single bound on the positive part is fixed throughout. -/
namespace Erdos332.Overlap
open Finset
noncomputable section
set_option autoImplicit false

def chart (H : ℕ) (F : Finset ℕ) (m : ℕ) (u v : Row) : Prop :=
  ∃ (r t : ℝ), 0 < r ∧ 0 < t ∧
  ∀ i j, i ≤ j → j < H →
    dot m (u i) (u j) - dot m (v i) (v j) =
      if i = j then t else r * (hits F (j-i) : ℝ)

def frame (A : Set ℕ) (H m : ℕ) (u v : Row) : Prop :=
  rich m H u v ∧ ∃ F, sample A H F ∧ chart H F m u v

def atCost (A : Set ℕ) (b : ℝ) (H : ℕ) : Prop :=
  ∃ (m : ℕ) (u v : Row), frame A H m u v ∧ ∀ i < H, en m (u i) ≤ b

def passes (A : Set ℕ) (b : ℝ) : Prop :=
  ∀ H : ℕ, 0 < H → atCost A b H

theorem frame.zero {A : Set ℕ} {k a N H m : ℕ} {u v : Row}
    (hf : frame A H m u v) (ha : k ≤ a) (hN : N ≤ H) (hz : emptyBand A k a N)
    (s : ℕ) (hs : s+k ≤ H-a) (hk : 0 < k) :
    dot m (seg u s k) (seg u (s+a) k) = dot m (seg v s k) (seg v (s+a) k) := by
  obtain ⟨_,F,hsam,r,t,_,_,hp⟩ := hf
  apply block_zero
  intro i j hi hj
  have h := hp (s+i) (s+a+j) (by omega) (by omega)
  rw [ite_eq_right (by omega),zero_hits (s:=s) hsam hN hz ha hi hj,
      Nat.cast_zero,mul_zero] at h
  exact sub_eq_zero.mp h

def ceilingAt (A : Set ℕ) (b C : ℝ) : Prop :=
  ∃ k N : ℕ, 0 < k ∧ k ≤ N ∧
    ∀ H m (u v : Row), N ≤ H → frame A H m u v →
      (∀ i < H, en m (u i) ≤ b) → cap m H u k C

theorem initial (A : Set ℕ) (b : ℝ) : ceilingAt A b b := by
  refine ⟨1,1,by omega,le_rfl,?_⟩
  intro H m u v _ _ he s hs
  simpa only [seg_one, Nat.cast_one,one_pow,mul_one] using he s (by omega)

theorem fall {A : Set ℕ} {b C : ℝ} (bad : holes A)
    (hc : ceilingAt A b C) : ceilingAt A b (C-1/2) := by
  obtain ⟨k,N,hk,_,hu⟩ := hc
  obtain ⟨a,N',ha,hd,hz⟩ := bad k hk
  refine ⟨a+a,N+N'+a+a, by omega, by omega,?_⟩
  intro H m u v hH hf he
  apply drop hk (by omega) hd (by omega) hf.1 (hu H m u v (by omega) hf he)
  exact fun s hs => hf.zero ha (by omega) hz s hs hk

theorem floor_cost {A : Set ℕ} {b C : ℝ} (h : passes A b)
    (hc : ceilingAt A b C) : 1 ≤ C := by
  obtain ⟨k,N,hk,hn,hu⟩ := hc
  obtain ⟨m,u,v,hf,he⟩ := h N (by omega)
  have hlo := hf.1 0 k hk (by omega)
  have hhi := hu N m u v le_rfl hf he 0 (by omega)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < k^2 by positivity)
  linarith only [hlo,hhi,en_nonneg m (seg v 0 k)]

theorem cost_two {A : Set ℕ} (h : passes A 2) : HasBoundedGaps (D_A A) := by
  by_contra hb
  have g := get_holes hb
  have hh := floor_cost h (fall g (fall g (fall g (initial A 2))))
  norm_num at hh

theorem iter {A : Set ℕ} (g : holes A) (b : ℝ) (n : ℕ) : ceilingAt A b (b-n/2) := by
  induction n with
  | zero => simpa using initial A b
  | succ n ih =>
    rw [Nat.cast_succ, show b-((n:ℝ)+1)/2=b-n/2-1/2 by ring]
    exact fall g ih

theorem sound {A : Set ℕ} {b : ℝ} (h : passes A b) : HasBoundedGaps (D_A A) := by
  by_contra hb
  obtain ⟨n,hn⟩ := exists_nat_gt (2*b)
  have hh := floor_cost h (iter (get_holes hb) b n)
  linarith

end
end Erdos332.Overlap
