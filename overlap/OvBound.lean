import OvFinite

/-! Distant blocks force a fixed loss in the energy of the next average. -/
namespace Erdos332.Overlap
open Finset
noncomputable section
set_option autoImplicit false

def cap (m H : ℕ) (u : Row) (k : ℕ) (C : ℝ) : Prop :=
  ∀ s, s+k ≤ H → en m (seg u s k) ≤ C*(k:ℝ)^2

theorem cap_mul {m H : ℕ} {u : Row} {k : ℕ} {C : ℝ} (hk : 0 < k)
    (h : cap m H u k C) (q : ℕ) (hq : 0 < q) : cap m H u (q*k) C := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases hz : q = 0
    · simpa [hz] using h
    intro s hs
    rw [Nat.succ_mul] at hs ⊢
    rw [seg_add, Nat.cast_add]
    exact concat (by positivity) (by positivity)
      (ih (by omega) s (by omega)) (h (s+q*k) (by omega))

def rich (m H : ℕ) (u v : Row) : Prop :=
  ∀ s k, 0 < k → s+k ≤ H →
    en m (seg v s k) + (k:ℝ)^2 ≤ en m (seg u s k)

theorem block_zero {m : ℕ} {u v : Row} {s a k : ℕ}
    (h : ∀ i j, i < k → j < k →
      dot m (u (s+i)) (u (s+a+j)) = dot m (v (s+i)) (v (s+a+j))) :
    dot m (seg u s k) (seg u (s+a) k) = dot m (seg v s k) (seg v (s+a) k) := by
  rw [seg_dot,seg_dot]
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
    h i j (mem_range.mp hi) (mem_range.mp hj)

theorem split_loss {m H : ℕ} {u v : Row} {k a : ℕ} {C : ℝ}
    (hk : 0 < k) (ha : a ≤ H) (hr : rich m H u v) (hc : cap m H u k C)
    (hz : ∀ s, s+k ≤ H-a →
      dot m (seg u s k) (seg u (s+a) k) = dot m (seg v s k) (seg v (s+a) k)) :
    cap m (H-a) (fun i => u i + u (i+a)) k (4*C-2) := by
  intro s hs
  rw [seg_pair,en_add,hz s hs]
  have h₁ := hc s (by omega)
  have h₂ := hc (s+a) (by omega)
  have v₁ := hr s k hk (by omega)
  have v₂ := hr (s+a) k hk (by omega)
  linarith only [h₁,h₂,v₁,v₂,pair_bound m (seg v s k) (seg v (s+a) k)]

theorem drop {m H : ℕ} {u v : Row} {k a : ℕ} {C : ℝ}
    (hk : 0 < k) (ha : a ≤ H) (hd : k ∣ a) (hp : 0 < a)
    (hr : rich m H u v) (hc : cap m H u k C)
    (hz : ∀ s, s+k ≤ H-a →
      dot m (seg u s k) (seg u (s+a) k) = dot m (seg v s k) (seg v (s+a) k)) :
    cap m H u (a+a) (C-1/2) := by
  have p := split_loss hk ha hr hc hz
  obtain ⟨q,hq⟩ := hd
  rw [Nat.mul_comm] at hq
  have hq0 : 0 < q := Nat.pos_of_ne_zero (fun he => by simp [he] at hq; omega)
  have p' := cap_mul hk p q hq0
  rw [← hq] at p'
  intro s hs
  have r := p' s (by omega)
  rw [seg_pair] at r
  rw [seg_add,Nat.cast_add]
  linarith only [r]

end
end Erdos332.Overlap
